function createQRCanvas(text, size) {
  const bytes = new TextEncoder().encode(text);
  const len = bytes.length;
  // QRコード バージョン1〜10 (誤り訂正レベルL) の容量テーブル
  const caps = new Array(0, 17, 32, 53, 78, 106, 134, 154, 192, 230, 271);
  const ecBytes = new Array(0, 7, 10, 15, 20, 26, 36, 40, 48, 60, 72);
  const blocks = new Array(0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4);
  let ver = 1;
  while (ver <= 10 && len + 2 > caps.at(ver)) ver++;
  const totalBytes = caps.at(ver) + 2;
  const ecTotal = ecBytes.at(ver);
  const numBlocks = blocks.at(ver);
  const dcPerBlock = Math.floor(totalBytes / numBlocks);
  const ecPerBlock = Math.floor(ecTotal / numBlocks);

  // ビット列の構築
  const bits = new Array();
  const push = (val, bLen) => { for (let i = bLen - 1; i >= 0; i--) bits.push((val >> i) & 1); };
  push(4, 4); // バイトモード
  push(len, ver < 10 ? 8 : 16);
  for (let i = 0; i < len; i++) push(bytes.at(i), 8);
  push(0, 4);
  while (bits.length % 8 !== 0) bits.push(0);
  const data = new Array();
  for (let i = 0; i < bits.length; i += 8) {
    let b = 0;
    for (let j = 0; j < 8; j++) b = (b << 1) | bits.at(i + j);
    data.push(b);
  }
  const pads = new Array(236, 17);
  let pIdx = 0;
  while (data.length < totalBytes) { data.push(pads.at(pIdx)); pIdx ^= 1; }

  // ガロア体 GF(256) 演算
  const exp = new Array(256), log = new Array(256);
  for (let i = 0, x = 1; i < 256; i++) { exp[i] = x; log[x] = i; x = (x << 1) ^ (x & 128 ? 285 : 0); }
  const mul = (a, b) => (a && b) ? exp[(log[a] + log[b]) % 255] : 0;
  let gen = new Array(1);
  for (let i = 0; i < ecPerBlock; i++) {
    const next = new Array(gen.length + 1).fill(0);
    for (let j = 0; j < gen.length; j++) { next[j] ^= gen.at(j); next[j + 1] ^= mul(gen.at(j), exp[i]); }
    gen = next;
  }

  // ブロック分割と誤り訂正符号生成
  const dBlocks = new Array(), eBlocks = new Array();
  let offset = 0;
  for (let b = 0; b < numBlocks; b++) {
    const extra = b >= numBlocks - (totalBytes % numBlocks) && (totalBytes % numBlocks) !== 0 ? 1 : 0;
    const bLen = dcPerBlock + extra;
    const chunk = data.slice(offset, offset + bLen);
    offset += bLen;
    dBlocks.push(chunk);
    const msg = chunk.concat(new Array(ecPerBlock).fill(0));
    for (let i = 0; i < bLen; i++) {
      const c = msg.at(i);
      if (c) for (let j = 0; j < gen.length; j++) msg[i + j] ^= mul(gen.at(j), c);
    }
    eBlocks.push(msg.slice(bLen));
  }
  // インターリーブ（データと誤り訂正の並べ替え）
  const allBytes = new Array();
  const maxD = Math.max(...dBlocks.map(b => b.length));
  for (let i = 0; i < maxD; i++) for (let b = 0; b < numBlocks; b++) if (i < dBlocks.at(b).length) allBytes.push(dBlocks.at(b).at(i));
  for (let i = 0; i < ecPerBlock; i++) for (let b = 0; b < numBlocks; b++) allBytes.push(eBlocks.at(b).at(i));

  const modSize = ver * 4 + 17;
  const grid = Array.from({ length: modSize }, () => new Array(modSize).fill(null));
  const isFunc = Array.from({ length: modSize }, () => new Array(modSize).fill(false));
  const setM = (r, c, v) => { grid.at(r)[c] = v; isFunc.at(r)[c] = true; };

  // ファインダパターン（3隅の四角）
  const finder = (r, c) => {
    for (let dr = -1; dr <= 7; dr++) for (let dc = -1; dc <= 7; dc++) {
      const nr = r + dr, nc = c + dc;
      if (nr >= 0 && nr < modSize && nc >= 0 && nc < modSize)
        setM(nr, nc, (dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6 && (dr === 0 || dr === 6 || dc === 0 || dc === 6 || (dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4))) ? 1 : 0);
    }
  };
  finder(0, 0); finder(0, modSize - 7); finder(modSize - 7, 0);

  // アライメントパターン（位置合わせの小さな四角）
  const alignPos = new Array(
    new Array(), new Array(), new Array(6, 18), new Array(6, 22), new Array(6, 26),
    new Array(6, 30), new Array(6, 34), new Array(6, 22, 38), new Array(6, 24, 42),
    new Array(6, 26, 46), new Array(6, 28, 50)
  );
  const ap = alignPos.at(ver);
  for (let i = 0; i < ap.length; i++) for (let j = 0; j < ap.length; j++) {
    if ((i === 0 && j === 0) || (i === 0 && j === ap.length - 1) || (i === ap.length - 1 && j === 0)) continue;
    const ar = ap.at(i), ac = ap.at(j);
    for (let dr = -2; dr <= 2; dr++) for (let dc = -2; dc <= 2; dc++)
      setM(ar + dr, ac + dc, (Math.abs(dr) === 2 || Math.abs(dc) === 2 || (dr === 0 && dc === 0)) ? 1 : 0);
  }

  // タイミングパターン＆ダークモジュール
  for (let i = 8; i < modSize - 8; i++) { setM(6, i, i % 2 === 0 ? 1 : 0); setM(i, 6, i % 2 === 0 ? 1 : 0); }
  setM(modSize - 8, 8, 1);

  // フォーマット情報（レベルL・マスク0: 111011111000100）
  const fmt = new Array(1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0);
  const c1 = new Array(new Array(8,0),new Array(8,1),new Array(8,2),new Array(8,3),new Array(8,4),new Array(8,5),new Array(8,7),new Array(8,8),new Array(7,8),new Array(5,8),new Array(4,8),new Array(3,8),new Array(2,8),new Array(1,8),new Array(0,8));
  const c2 = new Array(new Array(modSize-1,8),new Array(modSize-2,8),new Array(modSize-3,8),new Array(modSize-4,8),new Array(modSize-5,8),new Array(modSize-6,8),new Array(modSize-7,8),new Array(8,modSize-8),new Array(8,modSize-7),new Array(8,modSize-6),new Array(8,modSize-5),new Array(8,modSize-4),new Array(8,modSize-3),new Array(8,modSize-2),new Array(8,modSize-1));
  for (let i = 0; i < 15; i++) { setM(c1.at(i).at(0), c1.at(i).at(1), fmt.at(i)); setM(c2.at(i).at(0), c2.at(i).at(1), fmt.at(i)); }

  // バージョン情報（ver >= 7 の場合に必須）
  if (ver >= 7) {
    const verBits = new Array(null, null, null, null, null, null, null, 0x07c94, 0x085bc, 0x09a99, 0x0a4d3);
    let vb = verBits.at(ver);
    for (let i = 0; i < 18; i++) {
      const bit = (vb >> i) & 1;
      const r = Math.floor(i / 3), c = modSize - 11 + (i % 3);
      setM(r, c, bit); setM(c, r, bit);
    }
  }

  // データビット配置（マスク0適用）
  const allBits = new Array();
  allBytes.forEach(b => { for (let i = 7; i >= 0; i--) allBits.push((b >> i) & 1); });
  let bi = 0, up = true;
  for (let col = modSize - 1; col > 0; col -= 2) {
    if (col === 6) col--;
    for (let i = 0; i < modSize; i++) {
      const r = up ? modSize - 1 - i : i;
      for (let dx = 0; dx < 2; dx++) {
        const c = col - dx;
        if (!isFunc.at(r).at(c)) {
          const bit = bi < allBits.length ? allBits.at(bi++) : 0;
          grid.at(r)[c] = ((r + c) % 2 === 0) ? (bit ^ 1) : bit;
        }
      }
    }
    up = !up;
  }

  // 余白（クワイエットゾーン4マス）付きでCanvas描画
  const quiet = 4;
  const totalMod = modSize + quiet * 2;
  const scale = Math.max(3, Math.floor(size / totalMod));
  const canvas = document.createElement('canvas');
  canvas.width = canvas.height = totalMod * scale;
  const ctx = canvas.getContext('2d');
  ctx.fillStyle = '#ffffff';
  ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.fillStyle = '#000000';
  for (let r = 0; r < modSize; r++) for (let c = 0; c < modSize; c++) {
    if (grid.at(r).at(c)) ctx.fillRect((c + quiet) * scale, (r + quiet) * scale, scale, scale);
  }
  return canvas;
}

