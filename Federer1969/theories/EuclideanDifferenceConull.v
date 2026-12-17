(** Federer (1969), 4.3.20, p. 461. The level b-a of
    the subtraction map is in any prescribed Lebesgue-conull
    set for almost every pair (a,b), by 2.6.2(3), pp. 115–117,
    and translation invariance 2.7.16, pp. 134–135. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric InnerOwnNormTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  NormMetricSubtractContinuity HomeomorphismUP
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueTranslation EuclideanAdditiveGroup
  TopologicalBorel ContinuousBorelPreimages BorelRegularMeasureUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurePushforward
  ProductMeasure ProductSections ProductBorelRegularity ProductAlmostEverywhereSections ProductMeasureTranspose.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanDifferenceConull.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Xh := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Xn := (real_norm_metric_space hN).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hL := (@euclidean_lebesgue_is_measure R n).
Local Notation P := (product_measure hL hL).
Local Notation F := (fun z : (Xh*Xh)%type => (z.1-z.2 : Xh)).

Local Lemma difference_continuous : continuous F.
Proof.
have h := @inner_own_norm_homeomorphism R X _ (@euclidean_inner_productP R n).
have hPair := @continuous_product_maps Xh Xh Xn Xn
  (fun x => x) (fun x => x) (homeomorphism_inverse_continuous h) (homeomorphism_inverse_continuous h).
have hSub := @real_norm_metric_subtract_continuous R X _ hN.
have hI : continuous (fun z : (Xh*Xh)%type => (z.1-z.2 : Xn)).
  move=> z.
  exact: (@continuous_comp [the topologicalType of (Xh*Xh)%type]
    [the topologicalType of (Xn*Xn)%type] Xn (fun w => (w.1,w.2))
    (fun w => w.1-w.2) z (hPair z) (hSub (z.1,z.2))).
move=> z.
exact: (@continuous_comp [the topologicalType of (Xh*Xh)%type] Xn Xh
  (fun w => w.1-w.2) (fun x => x) z (hI z) ((homeomorphism_continuous h) (z.1-z.2))).
Qed.

(** Source for [euclidean_difference_pullback_conull]: the
    product almost-everywhere quantifier in Federer 4.3.20, p. 461. *)
Theorem euclidean_difference_pullback_conull (A : set Xh) :
  measure_almost_everywhere Leb A ->
  measure_almost_everywhere P [set z : (Xh*Xh)%type | A (z.2-z.1)].
Proof.
move=> hA.
have hReg := @euclidean_lebesgue_borel_regular R n.
have [B [hAB [hB eB]]] := borel_regular_cover hReg (~` A).
have hNull : Leb B=0%E by rewrite -eB.
pose SP := [set z : (Xh*Xh)%type | ~ B (F z)].
have [U hU] := @euclidean_countable_open_base R n.
have hRegP := @product_measure_borel_regular R Xh Xh Leb Leb hL hL U U hU hU hReg hReg.
have hBP : @borel_set [the topologicalType of (Xh*Xh)%type] SP.
  exact: (borel_set_complement (continuous_borel_preimage difference_continuous hB)).
have hSP := borel_regular_borel_measurable (product_measure_is_measure hL hL) hRegP hBP.
have hC := @euclidean_lebesgue_countably_measurable R n.
have hAE := @product_almost_everywhere_from_horizontal_sections R Xh Xh Leb Leb hL hL SP
  hC hC hSP.
have hSections : measure_almost_everywhere Leb [set y | measure_almost_everywhere Leb
    (product_horizontal_section SP y)].
  apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> y _.
  have h := congr1 (fun mu => mu B) (@euclidean_lebesgue_translation_pushforward R n (-y)).
  have eS : ~` product_horizontal_section SP y = euclidean_translation (-y) @^-1` B.
    apply/seteqP; split=> x.
    - change ((~ ~ B (x-y)) -> B (-y+x)).
      rewrite [(-y+x)]addrC; by case: (pselect (B (x-y)))=> // hNo hYes; case: (hYes hNo).
    - change (B (-y+x) -> ~ ~ B (x-y)).
      by rewrite [(-y+x)]addrC=> hx hnx; exact: hnx hx.
  change (Leb (~` product_horizontal_section SP y) = 0%E).
  by rewrite /measure_pushforward /= in h; rewrite eS h hNull.
have hNullSP : P (~` SP)=0%E := hAE hSections.
have hSwap := @product_measure_transpose R Xh Xh Leb Leb hL hL (~` SP).
rewrite hNullSP in hSwap.
apply: (@measure_null_subset R _ P (product_measure_is_measure hL hL) _ _ _ hSwap)=> z hz.
move=> hNZ; apply: hNZ.
exact: (hAB _ hz).
Qed.
End EuclideanDifferenceConull.
