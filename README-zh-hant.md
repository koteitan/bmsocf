[← Back](https://github.com/koteitan/bmsocf) | [Chinese (Simplified)](README-zh-hans.md) | [Chinese (Traditional)](README-zh-hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 用受 BMS 啟發的有限反映定義 $`\lvert Z_2\rvert`$ 的序數坍縮函數

我們在 Lean 中證明了以下等式。FR 表示有限反映（finite reflection）。

```math
\lvert Z_2\rvert
= \psi_{\mathrm{FR}}(J_\omega)
= \sup_{h \lt \omega} \psi_{\mathrm{FR}}(J_h).
```

$`J_h`$ 是對 $`h`$ 層有限圖式作反映所生成的樹的根。構造這棵樹時無需使用 Bashicu Matrix System（BMS）的矩陣或展開規則。允許在樹的每個節點任意標註可數序數，便得到一個很大的良序。坍縮函數利用這些標註，為每個參數指定一個可數序數。

## 章節

1. [有限反映與坍縮函數的定義](zh-hant/01-def.md) — 有限反映、詞的順序與有限項記法
2. [上界](zh-hant/02-upper.md) — 項的編碼與二階算術中最小元原理的證明
3. [下界](zh-hant/03-lower.md) — 用有限圖式的秩估計 BM4 中的位置

**主定理**　[Upper.lean](Upper.lean) 中的 `FR.upper` 給出上界，[FiniteReflection.lean](FiniteReflection.lean) 中的 `FR.lower` 給出下界。兩者合起來得到第一個等式 `FR.equality`，第二個等式由 `FR.limit` 給出。

這裡的 $`\lvert Z_2\rvert`$ 採用 [Z2BM4.Presentation 和 z2Ordinal](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean) 的定義。考慮自然數上的遞迴線性序，其比較關係由算術公式給出，且最小元原理在二階算術中有希爾伯特式證明。取所有這類線性序的序型的上確界。下界證明用到同一專案的 [z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean)。

## 重新驗證

將 [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) 連結指向的版本放在與本儲存庫同級的 `z2_eq_bm4` 目錄，先建置該專案。驗證時使用該專案的 Lean 4.33.0-rc1 和 Mathlib。在本儲存庫的根目錄執行以下指令。

```sh
leanman build -C .
```

## 參考文獻

### 論文

- Anton Freund, [Π¹₁-Comprehension as a Well-Ordering Principle](https://arxiv.org/pdf/1809.06759v3#page=2), *Advances in Mathematics* **355** (2019), 106767 — 本文採用定義 1.2 中的 Bachmann–Howard 型坍縮條件和第 6–7 頁的最小閉包構造。
- Rachel Hunter, [Well-Orderedness of the Bashicu Matrix System](https://arxiv.org/pdf/2307.04606v3), arXiv:2307.04606v3 (2024) — 定義 1.1 給出矩陣和展開規則，定理 2.7 證明 BMS 是良序。
- DH, 「Bashicu Matrix System ver. 4 の停止性と展開関係の整礎性」, 巨大数研究 Wiki (2026). [論文 PDF](https://googology.fandom.com/ja/wiki/%E3%83%95%E3%82%A1%E3%82%A4%E3%83%AB%3ABM4%28%E4%BD%9C%E6%88%90%E8%80%85%E6%83%85%E5%A0%B1%E4%BB%98%E3%81%8D%29.pdf), [發表文章](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ADeltaEta22223/BM4%E3%81%AE%E5%81%9C%E6%AD%A2%E6%80%A7%E8%A8%BC%E6%98%8E) — [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/tree/a5fd68e4825e7134bd5624f930d8243574a73b79) 採用了穩定標號的定義（定義 18.1）和展開時的下降性質（命題 19.1）。
- Toshiyasu Arai, [An ordinal analysis of Π<sub>N</sub>-Collection](https://arxiv.org/pdf/2311.12459v4#page=2), arXiv:2311.12459v4 (2025) — 本文參考定理 1.4，取各有限階段所得值的上確界。新井的二階算術包含依賴選擇公理。

### 定義與 Lean 形式化

- BashicuHyudora, [BASIC言語による巨大数のまとめ](https://googology.fandom.com/ja/wiki/%E3%83%A6%E3%83%BC%E3%82%B6%E3%83%BC%E3%83%96%E3%83%AD%E3%82%B0%3ABashicuHyudora/BASIC%E8%A8%80%E8%AA%9E%E3%81%AB%E3%82%88%E3%82%8B%E5%B7%A8%E5%A4%A7%E6%95%B0%E3%81%AE%E3%81%BE%E3%81%A8%E3%82%81#%E3%83%90%E3%82%B7%E3%82%AF%E8%A1%8C%E5%88%97%E6%95%B0%28Bashicu_matrix_number%29) — BMS 的原始定義。
- Koteitan, [バシク行列の数式的定義](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義) — 用於確定列之間祖先關係的父列定義。
- koteitan, [bms-wo-sigma-1](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean#L47) — 有限圖式的複製規則受 `Por.reflect` 中有限反映的啟發。
- Adam P. Goucher, [The proof-theoretic ordinal of Z₂ and the Bashicu matrix system](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) — Lean 證明採用該專案的證明論序數定義、下降證書和定理 `z2_eq_bm4`。

所用版本、Lean 程式碼改動和著作權聲明見 [THIRD_PARTY.md](THIRD_PARTY.md)。
