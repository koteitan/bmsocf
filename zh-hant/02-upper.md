[← Back](../README.md) | [Chinese (Simplified)](../zh-hans/02-upper.md) | [Chinese (Traditional)](../zh-hant/02-upper.md) | [English](../en/02-upper.md) | [Japanese](../ja/02-upper.md) | [Korean](../ko/02-upper.md)

# 5. 上界 — $`\psi_{\mathrm{FR}}(J_\omega) \le \lvert Z_2\rvert`$

[概述](../README-zh-hant.md) | [有限反映與坍縮函數的定義](01-def.md) | [下界](03-lower.md)

在理論外固定一個高度上限 $`h`$。將有限項 $`\mathrm{OT}_h`$ 嵌入自然數上的遞迴線性序，並在 $`Z_2`$ 中給出這個序的最小元原理的希爾伯特式證明。每個 $`h`$ 都有單獨的證明。

## 標準自然數上的編碼與比較

用 $`\pi`$ 表示 Mathlib 的 `Nat.pair`。項的編碼記為 $`E`$，詞的編碼記為 $`Q`$，空位或項的編碼記為 $`A`$。

```math
\begin{aligned}
E(P(i,u)) &= 1 + \pi(i,Q(u)), \cr
Q([]) &= 0, \cr
Q((n,a)::u) &= 1 + \pi(n,\pi(A(a),Q(u))), \cr
A(\bot) &= 0, \qquad A(t)=E(t).
\end{aligned}
```

$`E`$ 是單射，合法項的編碼恰好是滿足 `Codes.Active h` 的數。項的比較、詞的比較以及詞的所有標註是否都小於給定項的檢查同時遞迴進行。每次遞迴呼叫都使兩個輸入編碼的和減小，因此可以查閱按這個和從小到大計算的表。包括[附錄](01-def.md#下降證明的編碼)的證書檢查在內，合法性判定和比較都是原始遞迴的。

先按自然數的順序排列所有不是合法項編碼的數，隨後按[第 4 節](01-def.md)的順序排列合法項的編碼。將這個比較關係記為 $`R_h`$。表示空位的 0 小於任何合法項。在詞的中途，還要給剩餘的詞附上前一個圖式的編碼，因為同一個數在詞首和詞中有不同的讀法。

## 算術公式的附加條件

用算術公式表示原始遞迴函數與關係。為使任意模型中的函數輸出唯一，有候選輸出時取最小者，否則取 0。在標準自然數上，這與原函數一致。

令 $`G_h`$ 為 `Tables.termLaws` 與 `Tables.pathLaws` 的合取。兩者都只對數進行量化。前者規定子項的編碼較小、層數的上限以及[第 4 節](01-def.md)的比較規則等。後者要求對每個 $`i\le h`$，詞的比較能分解為首字母和餘下部分的比較，圖式滿足 `Forward`，且每次下降到下一個圖式都滿足 `Accepted`。選用如下算術公式來表示自然數上的序。

```math
\widehat R_h(x,y) \iff G_h \land R_h(x,y).
```

`Codes.Fits.sound` 證明 $`G_h`$ 在標準自然數上成立。因此這個公式在標準自然數上表示遞迴線性序。在 $`G_h`$ 為假的模型中，比較關係為空，每個非空集合都有極小元。以下考慮 $`G_h`$ 為真的模型。

## 模型內部的極小元

任取一個 Henkin 模型。以下所有集合都在模型的集合變數取值範圍內選取，用概括公理證明所需集合的存在性。簡記 $`R=R_h`$。

1. 令 $`A`$ 由不屬於任何無極小元集合的數構成。也就是說，若一個集合的每個元素在同一集合內都有比它小的元素，就把這個集合的所有元素排除。$`A`$ 向下封閉。事實上，若 $`y\,R\,x`$ 且某個反例集合包含 $`y`$，那麼向其中加入 $`x`$ 後仍是反例。由定義，$`A`$ 上的 $`R`$ 是良基的。
2. 只考慮直接子項都屬於 $`A`$ 的項。假設存在沒有極小元的非空詞集合。在非空詞中，先將首字母的資料值最小化，再將標註最小化，只保留以這個字母開頭的詞。去掉首字母後，剩餘的詞組成的集合仍無極小元。用概括公理收集所有具有這種反例的圖式。按[第 1 節](01-def.md)選出極小圖式，重複上述操作又可以下降到另一個這樣的圖式，矛盾。若先將層數最小化，參數的比較也有極小元。
3. 若有不屬於 $`A`$ 的數，取其中按自然數順序最小的一個，則它的直接子項都屬於 $`A`$。在滿足這一限制且不屬於 $`A`$ 的數中選取參數極小的 $`y`$。比較參數時，不表示項的數同樣按自然數順序放在最前面。
4. 在滿足 $`x\,R\,y`$ 且 $`x\notin A`$ 的數中，取按自然數順序最小的 $`x`$。若比較式的第二個條件成立，就與 $`A`$ 的向下封閉性矛盾。若第一個條件成立，$`x`$ 的直接子項都小於 $`y`$，且編碼也小於 $`x`$，故都屬於 $`A`$。於是 $`x`$ 自身與 $`y`$ 的選取矛盾。對於不表示項的數，最前面的自然數順序也會給出同樣的矛盾。

因此每個模型中都存在所需的極小元。由具有數和集合兩類變數的一階邏輯的完備性，`Tables.proof` 給出希爾伯特式證明。`FR.covered` 將每個片段嵌入這一表示。結合[第 4 節](01-def.md)的結果得到

```math
\begin{aligned}
\psi(J_h) &\lt \mathrm{otp}(\mathrm{OT}_h) \le \lvert Z_2\rvert, \cr
\psi(J_\omega) &= \sup_{h\lt\omega}\mathrm{otp}(\mathrm{OT}_h)
\le \lvert Z_2\rvert.
\end{aligned}
```

## Lean 形式化

下表列出[第 1 至 4 節](01-def.md)的定義和上界證明所用的檔案。

| 檔案 | Lean 驗證的內容 |
| --- | --- |
| [Collapse.lean](../Collapse.lean) | 在滿足有限支集上界與可數性條件的一般良序上定義 $`\psi`$，證明封閉性、最小性、比較公式、單射性、無空隙性、根的極限、詞的極小元 `kb_min` 和項的良基歸納 `terms_wf` |
| [FiniteReflection.lean](../FiniteReflection.lean) | 證書與下降的對應 `step_iff`，具體的 $`F(\Omega)`$ 的良基性 `head_wf`，坍縮函數 `psiFR`，根的極限 `limit`，[第 6 節](03-lower.md)的下界 `FR.lower` |
| [Terms.lean](../Terms.lean) | 有限項 $`\mathrm{OT}_h`$ 與值的唯一性，第 4 節的序型上下界 `root_lt_type` 和 `type_le_next`，所有片段的上確界 `sup_types`，從各片段的嵌入得到上界的 `upper_of_covered` |
| [Compare.lean](../Compare.lean) | 有限項的比較函數 `before`，以及合法項的比較結果與序數大小一致的定理 `before_iff` |
| [Internal.lean](../Internal.lean) | 在模型內部將極小元原理從圖式傳遞到詞，再從詞傳遞到項的 `words`、`terms` 和 `minimum` |
| [Arithmetic.lean](../Arithmetic.lean) | 用算術公式表示數值函數和條件，證明它們在各模型中的解釋 |
| [Guard.lean](../Guard.lean) | 帶條件比較的最小元原理 `guarded_minimum`、希爾伯特式證明 `Tables.proof` 和 `Presentation` 的構造 |
| [Primitive.lean](../Primitive.lean) | 原始遞迴表的構造及其到算術公式的轉換 |
| [Checker.lean](../Checker.lean) | 11 條規則的數值檢查、與證書謂詞的等價性 `verify_iff`、原始遞迴性 `verifyPR` |
| [Codes.lean](../Codes.lean) | 有限項的編碼、合法性的兩個方向 `names_active` 和 `active_names`、比較的一致性 `lt_iff` |
| [Recursive.lean](../Recursive.lean) | 數值編碼上合法性判定和比較的原始遞迴性 `activePR`、`ltPR`、`lexPR` |
| [Upper.lean](../Upper.lean) | 各片段的嵌入 `FR.covered`、上界 `FR.upper` 和主定理 `FR.equality` |

[附錄中的證書](01-def.md#下降證明的編碼)所用的規則編號與 [FiniteReflection.lean](../FiniteReflection.lean#L42-L68) 的對應關係如下。

| 編號 | 作用 | 行的類型 |
| --- | --- | --- |
| 0–2 | 讀出初始假設 | `order`、`bounded`、`ancestor` |
| 3–4 | 應用傳遞律、由邊推出次序 | `trans`、`forget` |
| 5 | 檢查有限反映的共同前提 $`P`$ | `prepare` |
| 6–10 | 導出副本的位置和邊 | `prefixOrder`、`imageBound`、`prefixRow`、`inside`、`boundary` |

副本內部的次序和邊的保持都由 `inside` 處理。規則和下降的定義採用 [CertificateSyntax.lean](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateSyntax.lean) 中的 `Rule` 和 `Accepted`。

[第 1 節的良基性論證](01-def.md#良基性的依據)用 [CertificateRank.initial](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateRank.lean#L26) 給出共同上界，用 [CertificateTraceSound.transfer](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/CertificateTraceSound.lean#L50) 降低上界。[Reflection.internalMinimum](../Reflection.lean) 證明模型內部存在極小元。

這裡的遞迴性通過 Lean 的 `PrimrecRel` 和 `ComputablePred` 證明。可以直接執行 `Compare.lean` 中的 `before`。證書檢查和合法性定義為命題，專案中不包含獨立的檢查程式。

## 與已有構造的關係

- [bms-wo-sigma-1 中的 Por.reflect](https://github.com/koteitan/bms-wo-sigma-1/blob/a5fd68e4825e7134bd5624f930d8243574a73b79/Por/Reflection.lean) 將內部的邊和較低層的上端點謂詞作為一個有限圖式同時反映。第 1 節採用其中的正資訊。若 $`Y`$ 含重複項，可對不同的點按升序反映，再恢復原來的索引。固定 $`h`$ 時的可證性使用 `z2_eq_bm4` 的有限層解釋。我們沒有假設兩個關係的外延相同。
- 坍縮條件屬於 [Freund, Π¹₁-Comprehension as a Well-Ordering Principle, 定義 1.2 與命題 2.6](https://arxiv.org/pdf/1809.06759) 中的 Bachmann–Howard 類型。這裡選用附有有限反映證明的下降序列作為輸入，每個非空標註都是支集的元素。
- 在理論外固定有限階段再取上確界的做法參考了[新井論文的定理 1.4](https://arxiv.org/pdf/2311.12459#page=2) 和 [oa-of-pi-n-collection-lean 的對應表](https://github.com/koteitan/oa-of-pi-n-collection-lean/blob/04b889b95cc7d6f319b3175add67936b1acb0b2e/notes/00-paper-map.md)。該論文在此處的 $`Z_2`$ 中包含相依選擇公理。本文固定使用 [Item1SchemaChallenge.Z2](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean)。我們不主張 $`J_h`$ 與新井的 $`I_N`$ 存在對應關係，也不主張兩個 $`\psi`$ 函數逐階段一致。

---

[概述](../README-zh-hant.md) | [有限反映與坍縮函數的定義](01-def.md) | [下界](03-lower.md)
