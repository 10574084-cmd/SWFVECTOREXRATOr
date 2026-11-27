/* SWF Vector Extractor v2 rasterizer
   Renders isolated SWF symbols through Ruffle's Canvas backend and exports transparent PNGs.
   All processing stays in the browser. */
(function (global) {
  "use strict";
  const DEFINITION_TAGS = new Set([
    2, 6, 7, 8, 10, 11, 13, 14, 20, 21, 22, 23, 24, 32, 33, 34, 35,
    36, 37, 39, 41, 46, 48, 56, 60, 61, 69, 73, 74, 75, 76, 78, 83,
    84, 87, 88, 90, 91, 93
  ]);
  const SHAPE_TAGS = new Set([2, 22, 32, 83, 46, 84]);
  const SPRITE_TAG = 39;
  const MAX_DIMENSION = 1800;

  function u16(view, p) { return view.getUint16(p, true); }
  function u32(view, p) { return view.getUint32(p, true); }
  function concat(parts) {
    let size = 0;
    for (const p of parts) size += p.length;
    const out = new Uint8Array(size);
    let at = 0;
    for (const p of parts) { out.set(p, at); at += p.length; }
    return out;
  }
  function readBits(bytes, startBit, count) {
    let value = 0;
    for (let i = 0; i < count; i++) {
      const bit = startBit + i;
      value = value * 2 + ((bytes[Math.floor(bit / 8)] >> (7 - (bit % 8))) & 1);
    }
    return value;
  }
  function readSignedBits(bytes, startBit, count) {
    if (!count) return 0;
    const value = readBits(bytes, startBit, count);
    const sign = Math.pow(2, count - 1);
    return value >= sign ? value - Math.pow(2, count) : value;
  }
  function readRect(bytes, offset) {
    const n = readBits(bytes, offset * 8, 5);
    let bit = offset * 8 + 5;
    const vals = [];
    for (let i = 0; i < 4; i++) { vals.push(readSignedBits(bytes, bit, n)); bit += n; }
    return { xmin: vals[0], xmax: vals[1], ymin: vals[2], ymax: vals[3], end: Math.ceil(bit / 8) };
  }
  function signedBitCount(values) {
    for (let n = 1; n <= 31; n++) {
      const min = -Math.pow(2, n - 1), max = Math.pow(2, n - 1) - 1;
      if (values.every(v => v >= min && v <= max)) return n;
    }
    throw new Error("Un valor de coordenadas SWF supera 31 bits.");
  }
  class BitWriter {
    constructor() { this.bytes = []; this.byte = 0; this.used = 0; }
    put(value, count) {
      const unsigned = value < 0 ? Math.pow(2, count) + value : value;
      for (let i = count - 1; i >= 0; i--) {
        const bit = Math.floor(unsigned / Math.pow(2, i)) % 2;
        this.byte = (this.byte << 1) | bit;
        this.used++;
        if (this.used === 8) { this.bytes.push(this.byte); this.byte = 0; this.used = 0; }
      }
    }
    finish() { if (this.used) this.bytes.push(this.byte << (8 - this.used)); return new Uint8Array(this.bytes); }
  }
  function encodeRect(rect) {
    const vals = [rect.xmin, rect.xmax, rect.ymin, rect.ymax];
    const n = signedBitCount(vals);
    const w = new BitWriter();
    w.put(n, 5);
    for (const v of vals) w.put(v, n);
    return w.finish();
  }
  function encodeMatrix(tx, ty) {
    const n = signedBitCount([tx, ty]);
    const w = new BitWriter();
    w.put(0, 1); // HasScale
    w.put(0, 1); // HasRotate
    w.put(n, 5);
    w.put(tx, n);
    w.put(ty, n);
    return w.finish();
  }
  function writeTag(code, payload) {
    const len = payload.length;
    if (len < 63) {
      const h = (code << 6) | len;
      return concat([new Uint8Array([h & 255, (h >> 8) & 255]), payload]);
    }
    const h = (code << 6) | 63;
    const ext = new Uint8Array(6);
    ext[0] = h & 255; ext[1] = (h >> 8) & 255;
    new DataView(ext.buffer).setUint32(2, len, true);
    return concat([ext, payload]);
  }
  async function inflateZlib(bytes) {
    if (!("DecompressionStream" in global)) throw new Error("Este navegador no permite descomprimir datos SWF.");
    const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("deflate"));
    return new Uint8Array(await new Response(stream).arrayBuffer());
  }
  async function normalizeSWF(buffer) {
    let bytes = new Uint8Array(buffer);
    const signature = String.fromCharCode(bytes[0], bytes[1], bytes[2]);
    if (signature === "CWS") {
      const body = await inflateZlib(bytes.slice(8));
      const out = new Uint8Array(8 + body.length);
      out.set(bytes.slice(0, 8), 0);
      out.set(body, 8);
      out[0] = 70;
      new DataView(out.buffer).setUint32(4, out.length, true);
      return out;
    }
    if (signature === "ZWS") throw new Error("Este archivo usa compresión ZWS/LZMA; todavía no está soportada.");
    if (signature !== "FWS") throw new Error("El archivo no tiene una cabecera SWF válida.");
    return bytes;
  }
  function parseMovie(bytes) {
    if (bytes.length < 12) throw new Error("SWF demasiado pequeño.");
    const rect = readRect(bytes, 8);
    const frameHeaderAt = rect.end;
    const frameRateRaw = bytes.slice(frameHeaderAt, frameHeaderAt + 2);
    const frameRate = Math.max(1, new DataView(frameRateRaw.buffer, frameRateRaw.byteOffset, 2).getUint16(0, true) / 256);
    const frameCount = u16(new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength), frameHeaderAt + 2);
    const tagsAt = frameHeaderAt + 4;
    const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const tags = [];
    let p = tagsAt, guard = 0;
    while (p + 2 <= bytes.length && guard++ < 200000) {
      const start = p, h = u16(view, p); p += 2;
      const code = h >>> 6;
      let len = h & 63;
      if (len === 63) {
        if (p + 4 > bytes.length) break;
        len = u32(view, p); p += 4;
      }
      if (p + len > bytes.length) break;
      tags.push({ code: code, p: p, len: len, raw: bytes.slice(start, p + len) });
      p += len;
      if (code === 0) break;
    }
    return {
      bytes: bytes, rect: rect, frameRate: frameRate, frameRateRaw: frameRateRaw,
      frameCount: frameCount, tags: tags, view: view
    };
  }
  function getId(movie, tag) {
    return tag.len >= 2 ? u16(movie.view, tag.p) : null;
  }
  function parseNames(movie) {
    const names = new Map();
    for (const tag of movie.tags) {
      if (tag.code !== 56 && tag.code !== 76) continue;
      let p = tag.p;
      if (p + 2 > tag.p + tag.len) continue;
      const count = u16(movie.view, p); p += 2;
      for (let i = 0; i < count && p + 3 <= tag.p + tag.len; i++) {
        const id = u16(movie.view, p); p += 2;
        const start = p;
        while (p < tag.p + tag.len && movie.bytes[p] !== 0) p++;
        const name = new TextDecoder("utf-8").decode(movie.bytes.slice(start, p));
        p++;
        if (name) names.set(id, name);
      }
    }
    return names;
  }
  function makeWrapper(movie, id, rect, tx, ty) {
    const headerRect = encodeRect(rect);
    const frameHeader = concat([movie.frameRateRaw, new Uint8Array([1, 0])]);
    const definitions = [];
    for (const tag of movie.tags) {
      if (DEFINITION_TAGS.has(tag.code) && tag.code !== 0) definitions.push(tag.raw);
    }
    const place = new Uint8Array([6, 1, 0, id & 255, (id >> 8) & 255]);
    const placeTag = writeTag(26, concat([place, encodeMatrix(tx, ty)]));
    const show = writeTag(1, new Uint8Array(0));
    const end = writeTag(0, new Uint8Array(0));
    const body = concat([headerRect, frameHeader].concat(definitions, [placeTag, show, end]));
    const out = new Uint8Array(8 + body.length);
    out.set([70, 87, 83, movie.bytes[3]], 0);
    new DataView(out.buffer).setUint32(4, out.length, true);
    out.set(body, 8);
    return out;
  }
  function shapeRect(movie, tag) {
    if (tag.len < 8) return null;
    try { return readRect(movie.bytes, tag.p + 2); } catch (_) { return null; }
  }
  function stageForSymbol(movie, tag) {
    const pad = 240; // 12 px of transparent breathing room.
    if (SHAPE_TAGS.has(tag.code)) {
      const r = shapeRect(movie, tag);
      if (r && r.xmax > r.xmin && r.ymax > r.ymin) {
        const minX = r.xmin - pad, minY = r.ymin - pad;
        const maxX = r.xmax + pad, maxY = r.ymax + pad;
        return { rect: { xmin: 0, ymin: 0, xmax: maxX - minX, ymax: maxY - minY }, tx: -minX, ty: -minY };
      }
    }
    const r = movie.rect;
    const w = Math.max(400, r.xmax - r.xmin), h = Math.max(400, r.ymax - r.ymin);
    const minX = r.xmin - Math.floor(w / 2), minY = r.ymin - Math.floor(h / 2);
    return {
      rect: { xmin: 0, ymin: 0, xmax: w * 2, ymax: h * 2 },
      tx: -minX, ty: -minY
    };
  }
  function safeName(s) {
    return String(s || "").normalize("NFKD").replace(/[\u0300-\u036f]/g, "")
      .replace(/[^a-zA-Z0-9._-]+/g, "_").replace(/^_+|_+$/g, "").slice(0, 70) || "sin_nombre";
  }
  function categoryFor(name) {
    const n = String(name || "").toLowerCase();
    if (/(background|backdrop|(^|[_ -])bg([_ -]|$)|stage|sky|ground|scene|environment|fondo|paisaje)/i.test(n)) return "Backgrounds";
    if (/(character|(^|[_ -])char([_ -]|$)|player|hero|enemy|(^|[_ -])bf([_ -]|$)|(^|[_ -])gf([_ -]|$)|dad|mom|npc|personaje|protagonist|avatar)/i.test(n)) return "Characters";
    return "Other_Assets";
  }
  function pngBlob(canvas) {
    return new Promise((resolve, reject) => canvas.toBlob(b => b ? resolve(b) : reject(new Error("No se pudo crear el PNG.")), "image/png"));
  }
  async function decodeJpegToPng(jpegBytes, alphaBytes) {
    const url = URL.createObjectURL(new Blob([jpegBytes], { type: "image/jpeg" }));
    try {
      const img = new Image();
      await new Promise((resolve, reject) => {
        img.onload = resolve; img.onerror = () => reject(new Error("JPEG no válido."));
        img.src = url;
      });
      const canvas = document.createElement("canvas");
      canvas.width = img.naturalWidth; canvas.height = img.naturalHeight;
      const ctx = canvas.getContext("2d", { willReadFrequently: true });
      ctx.drawImage(img, 0, 0);
      if (alphaBytes && alphaBytes.length >= canvas.width * canvas.height) {
        const frame = ctx.getImageData(0, 0, canvas.width, canvas.height);
        for (let i = 0, p = 3; i < alphaBytes.length && p < frame.data.length; i++, p += 4) frame.data[p] = alphaBytes[i];
        ctx.putImageData(frame, 0, 0);
      }
      return { blob: await pngBlob(canvas), width: canvas.width, height: canvas.height };
    } finally { URL.revokeObjectURL(url); }
  }
  async function decodeLossless(movie, tag) {
    const isAlpha = tag.code === 36;
    const p = tag.p, end = p + tag.len;
    if (tag.len < 7) throw new Error("Bitmap lossless incompleto.");
    const format = movie.bytes[p + 2], width = u16(movie.view, p + 3), height = u16(movie.view, p + 5);
    if (!width || !height || width * height > 16000000) throw new Error("Dimensiones de bitmap fuera de límite.");
    let q = p + 7, paletteCount = 0;
    if (format === 3) { paletteCount = movie.bytes[q] + 1; q++; }
    const raw = await inflateZlib(movie.bytes.slice(q, end));
    const canvas = document.createElement("canvas");
    canvas.width = width; canvas.height = height;
    const ctx = canvas.getContext("2d");
    const out = ctx.createImageData(width, height);
    if (format === 3) {
      const stride = Math.ceil(width / 4) * 4;
      const entrySize = isAlpha ? 4 : 3;
      const palette = [];
      let at = 0;
      for (let i = 0; i < paletteCount; i++) {
        let r = raw[at++], g = raw[at++], b = raw[at++], a = isAlpha ? raw[at++] : 255;
        if (isAlpha && a > 0 && a < 255) {
          r = Math.min(255, Math.round(r * 255 / a)); g = Math.min(255, Math.round(g * 255 / a)); b = Math.min(255, Math.round(b * 255 / a));
        }
        palette.push([r, g, b, a]);
      }
      for (let y = 0; y < height; y++) for (let x = 0; x < width; x++) {
        const index = raw[at + y * stride + x], color = palette[index] || [0, 0, 0, 0];
        const k = (y * width + x) * 4;
        out.data[k] = color[0]; out.data[k + 1] = color[1]; out.data[k + 2] = color[2]; out.data[k + 3] = color[3];
      }
    } else if (format === 4) {
      const stride = Math.ceil((width * 2) / 4) * 4;
      for (let y = 0; y < height; y++) for (let x = 0; x < width; x++) {
        const at = y * stride + x * 2, val = raw[at] | (raw[at + 1] << 8);
        const k = (y * width + x) * 4;
        out.data[k] = Math.round(((val >> 10) & 31) * 255 / 31);
        out.data[k + 1] = Math.round(((val >> 5) & 31) * 255 / 31);
        out.data[k + 2] = Math.round((val & 31) * 255 / 31);
        out.data[k + 3] = 255;
      }
    } else if (format === 5) {
      for (let i = 0; i < width * height; i++) {
        const at = i * 4, k = at;
        let a = isAlpha ? raw[at] : 255, r = raw[at + 1], g = raw[at + 2], b = raw[at + 3];
        if (isAlpha && a > 0 && a < 255) {
          r = Math.min(255, Math.round(r * 255 / a)); g = Math.min(255, Math.round(g * 255 / a)); b = Math.min(255, Math.round(b * 255 / a));
        }
        out.data[k] = r; out.data[k + 1] = g; out.data[k + 2] = b; out.data[k + 3] = a;
      }
    } else throw new Error("Formato de bitmap Lossless " + format + " no soportado.");
    ctx.putImageData(out, 0, 0);
    return { blob: await pngBlob(canvas), width: width, height: height };
  }
  async function extractBitmaps(movie, names) {
    const results = [];
    let count = 0;
    for (const tag of movie.tags) {
      try {
        let decoded = null, id = getId(movie, tag);
        if (tag.code === 21) {
          decoded = await decodeJpegToPng(movie.bytes.slice(tag.p + 2, tag.p + tag.len));
        } else if (tag.code === 35 || tag.code === 90) {
          const alphaOffset = u32(movie.view, tag.p + 2);
          const jpegStart = tag.p + (tag.code === 90 ? 8 : 6);
          let alphaStart = tag.p + 6 + alphaOffset;
          if (alphaStart < jpegStart || alphaStart > tag.p + tag.len) alphaStart = jpegStart + alphaOffset;
          const jpeg = movie.bytes.slice(jpegStart, alphaStart);
          let alpha = null;
          if (alphaStart < tag.p + tag.len) alpha = await inflateZlib(movie.bytes.slice(alphaStart, tag.p + tag.len));
          decoded = await decodeJpegToPng(jpeg, alpha);
        } else if (tag.code === 20 || tag.code === 36) {
          decoded = await decodeLossless(movie, tag);
        }
        if (decoded) {
          count++;
          const name = names.get(id) || ("Bitmap_" + id);
          results.push({
            path: categoryFor(name) + "/Images/" + safeName(name) + "_ID" + id + ".png",
            blob: decoded.blob, name: name, id: id, width: decoded.width, height: decoded.height
          });
        }
      } catch (e) {
        results.push({ error: "Bitmap ID " + getId(movie, tag) + ": " + e.message });
      }
    }
    return results;
  }
  async function createRenderer() {
    if (!global.RufflePlayer || !global.RufflePlayer.newest) throw new Error("Ruffle no está cargado.");
    const host = document.createElement("div");
    host.style.cssText = "position:fixed;left:-5000px;top:0;z-index:-10;opacity:.02;pointer-events:none;overflow:hidden;";
    const player = global.RufflePlayer.newest().createPlayer();
    player.style.display = "block";
    player.style.background = "transparent";
    host.appendChild(player);
    document.body.appendChild(host);
    return { host: host, player: player };
  }
  async function renderSymbol(engine, movie, tag, frameRate) {
    const id = getId(movie, tag);
    const stage = stageForSymbol(movie, tag);
    const widthPx = Math.max(1, (stage.rect.xmax - stage.rect.xmin) / 20);
    const heightPx = Math.max(1, (stage.rect.ymax - stage.rect.ymin) / 20);
    const scale = Math.min(1.5, MAX_DIMENSION / Math.max(widthPx, heightPx));
    engine.player.style.width = Math.ceil(widthPx * scale) + "px";
    engine.player.style.height = Math.ceil(heightPx * scale) + "px";
    const wrapper = makeWrapper(movie, id, stage.rect, stage.tx, stage.ty);
    await engine.player.ruffle().load({
      data: wrapper,
      mimeType: "application/x-shockwave-flash",
      autoplay: "on",
      wmode: "transparent",
      preferredRenderer: "canvas",
      allowScriptAccess: false
    });
    engine.player.ruffle().resume();
    await new Promise(r => setTimeout(r, Math.max(110, 1000 / Math.max(1, frameRate) * 1.25)));
    return null;
  }
  async function captureTransparentPNG(player) {
    const root = player.shadowRoot;
    if (!root) throw new Error("Ruffle no expuso su área de dibujo.");
    let canvases = Array.from(root.querySelectorAll("canvas")).filter(c => c.width > 2 && c.height > 2);
    if (!canvases.length) throw new Error("No se encontró el canvas de Ruffle. Prueba actualizar el navegador.");
    canvases.sort((a, b) => (b.width * b.height) - (a.width * a.height));
    const source = canvases[0];
    const copy = document.createElement("canvas");
    copy.width = source.width; copy.height = source.height;
    const ctx = copy.getContext("2d", { willReadFrequently: true });
    ctx.clearRect(0, 0, copy.width, copy.height);
    ctx.drawImage(source, 0, 0);
    let image;
    try { image = ctx.getImageData(0, 0, copy.width, copy.height); }
    catch (_) { throw new Error("El canvas de Ruffle no permite leer los píxeles en este modo."); }
    const d = image.data;
    let minX = copy.width, minY = copy.height, maxX = -1, maxY = -1;
    for (let y = 0; y < copy.height; y++) {
      for (let x = 0; x < copy.width; x++) {
        if (d[(y * copy.width + x) * 4 + 3] > 6) {
          if (x < minX) minX = x; if (x > maxX) maxX = x;
          if (y < minY) minY = y; if (y > maxY) maxY = y;
        }
      }
    }
    if (maxX < minX || maxY < minY) return null;
    const pad = 2;
    minX = Math.max(0, minX - pad); minY = Math.max(0, minY - pad);
    maxX = Math.min(copy.width - 1, maxX + pad); maxY = Math.min(copy.height - 1, maxY + pad);
    const out = document.createElement("canvas");
    out.width = maxX - minX + 1; out.height = maxY - minY + 1;
    out.getContext("2d").drawImage(copy, minX, minY, out.width, out.height, 0, 0, out.width, out.height);
    return await pngBlob(out);
  }
  function sleep(ms) { return new Promise(resolve => setTimeout(resolve, ms)); }
  async function extract(file, options, onProgress) {
    const notify = typeof onProgress === "function" ? onProgress : function () {};
    const bytes = await normalizeSWF(await file.arrayBuffer());
    const movie = parseMovie(bytes);
    const names = parseNames(movie);
    const output = [];
    const errors = [];
    notify({ stage: "bitmaps", message: "Convirtiendo imágenes a PNG…", done: 0, total: 0 });
    const bitmaps = await extractBitmaps(movie, names);
    for (const b of bitmaps) {
      if (b.blob) output.push({ path: b.path, blob: b.blob });
      else if (b.error) errors.push(b.error);
    }
    const symbols = movie.tags.filter(t => SHAPE_TAGS.has(t.code) || t.code === SPRITE_TAG);
    const shapes = symbols.filter(t => SHAPE_TAGS.has(t.code));
    const sprites = symbols.filter(t => t.code === SPRITE_TAG);
    const maxShapes = Math.min(shapes.length, options.maxShapes || 300);
    const maxSprites = Math.min(sprites.length, options.maxSprites || 80);
    const engine = await createRenderer();
    let renderedShapes = 0, renderedFrames = 0;
    try {
      for (let i = 0; i < maxShapes; i++) {
        const tag = shapes[i], id = getId(movie, tag), name = names.get(id) || ("Vector_" + id);
        try {
          await renderSymbol(engine, movie, tag, movie.frameRate);
          let blob = null;
          for (let attempt = 0; attempt < 3 && !blob; attempt++) {
            await sleep(90);
            blob = await captureTransparentPNG(engine.player);
          }
          if (blob) {
            output.push({ path: categoryFor(name) + "/Vectors/" + safeName(name) + "_ID" + id + ".png", blob: blob });
            renderedShapes++;
          }
        } catch (e) { errors.push("Vector ID " + id + ": " + e.message); }
        notify({ stage: "vectors", message: "Rasterizando vectores " + (i + 1) + "/" + maxShapes, done: i + 1, total: maxShapes });
      }
      const frameLimit = Math.max(1, Math.min(120, Number(options.maxFrames) || 24));
      for (let i = 0; i < maxSprites; i++) {
        const tag = sprites[i], id = getId(movie, tag);
        const frameCount = tag.len >= 4 ? u16(movie.view, tag.p + 2) : 1;
        const framesToRender = Math.min(frameCount || 1, frameLimit);
        try {
          await renderSymbol(engine, movie, tag, movie.frameRate);
          for (let frame = 0; frame < framesToRender; frame++) {
            if (frame > 0) await sleep(1000 / Math.max(1, movie.frameRate) + 35);
            const blob = await captureTransparentPNG(engine.player);
            if (blob) {
              output.push({
                path: "Animations/Sprite_ID" + id + "/Frame_" + String(frame + 1).padStart(4, "0") + ".png",
                blob: blob
              });
              renderedFrames++;
            }
            notify({
              stage: "animations",
              message: "Renderizando sprites " + (i + 1) + "/" + maxSprites + " · fotograma " + (frame + 1) + "/" + framesToRender,
              done: renderedFrames, total: Math.max(1, maxSprites * frameLimit)
            });
          }
        } catch (e) { errors.push("Sprite ID " + id + ": " + e.message); }
      }
    } finally {
      if (engine.player) { try { engine.player.ruffle().suspend(); } catch (_) {} }
      engine.host.remove();
    }
    const skipped = (shapes.length - maxShapes) + (sprites.length - maxSprites);
    const report = [
      "SWF Vector Extractor v2",
      "Archivo: " + file.name,
      "FPS del SWF: " + movie.frameRate,
      "Símbolos vectoriales encontrados: " + shapes.length,
      "Vectores rasterizados: " + renderedShapes,
      "Sprites encontrados: " + sprites.length,
      "Fotogramas PNG exportados: " + renderedFrames,
      "Bitmaps PNG exportados: " + bitmaps.filter(b => b.blob).length,
      "Símbolos omitidos por límites de seguridad/rendimiento: " + skipped,
      "Errores o recursos no compatibles: " + errors.length,
      "",
      "Los recursos gráficos están exportados como PNG. Las zonas transparentes se conservan cuando el SWF y Ruffle las proporcionan.",
      "Los nombres de carpetas Characters/Backgrounds se asignan usando nombres de símbolos del SWF; los símbolos sin nombre se guardan en Other_Assets.",
      "Los sprites se exportan como secuencias PNG. El número de fotogramas está limitado por la opción elegida.",
      "",
      errors.slice(0, 100).join("\n")
    ].join("\n");
    return {
      files: output, report: report,
      counts: {
        images: bitmaps.filter(b => b.blob).length,
        vectors: renderedShapes, shapesFound: shapes.length,
        sprites: sprites.length, frames: renderedFrames,
        output: output.length, skipped: skipped, errors: errors.length
      }
    };
  }
  global.SWFRasterizer = { extract: extract };
})(window);