(** Giusti (2003), Lemma 8.1, pp. 264–265. Apply the scalar
    quadratic estimate to each component, then sum the estimates
    using the squared Euclidean length. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm EuclideanLebesgueDimensions NormMetric RealNormUP HilbertFormCompactness
  EuclideanScalarCoordinateMaps Hom NormClassOneUP NormClassOneLinearPostcompose
  NormClassOneDirectionalField NormClassZeroScalarProduct NormDifferentialUP
  DifferenceQuotientBasics MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SegmentAverageFubini VectorDaniellPairingMeasurability
  EllipticIntegrationByParts EllipticEnergySums.
From Giusti2003 Require Import SmoothDifferenceQuotientSquare.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VectorDifferenceSquare.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Variables (u : X -> Y) (D : X -> Hom X Y).
Hypothesis hD : is_norm_class_one_field NX NY setT u D.

Theorem giusti_8_1_vector_difference_square (K : set XT) (e : X) (t a : R) :
  t != 0 -> compact K -> (forall x, ~ K x -> D x e = 0) ->
  Int (fun x => (NY (D x e))^+2) a ->
  exists b : R, Int (fun x => (NY (difference_quotient_dir u e t x))^+2) b /\
    `|b| <= a.
Proof.
move=> ht hK hOff hA.
pose coord := @euclidean_scalar_coordinate_map R k.
pose F (i : 'I_k) x := (D x e i)^+2.
pose G (i : 'I_k) x := (difference_quotient_dir u e t x i)^+2.
have eNorm v : (NY v)^+2 = \sum_(i < k) (v i)^+2.
  rewrite inner_norm_sqr /euclidean_inner_product.
  by apply: eq_bigr=> i _; rewrite expr2.
have hC i := @norm_class_one_linear_postcompose R X Y R^o NX NY NS hNX hNS
  setT u D (coord i) hD (euclidean_scalar_coordinate_bounded i).
have hComp i : exists c : R, Int (F i) c.
  pose v x := D x e i.
  have hV := @norm_class_one_directional_continuous R X R^o NX NS hNX hNS
    setT _ _ e (hC i).
  have hSq : norm_class_zero NX NS setT (F i).
    have -> : F i = fun x => v x * v x by apply: funext=> x; rewrite /F expr2.
    exact: (@norm_class_zero_scalar_product R X R^o NX NS hNS setT v v hV hV).
  have hM := @segment_class_measurable R m (F i) hSq.
  have hLe x : `|F i x| <= (NY (D x e))^+2.
    rewrite /F (ger0_norm (sqr_ge0 _)) eNorm.
    rewrite (bigD1 i) //= lerDl.
    exact: sumr_ge0 (fun j _ => sqr_ge0 (D x e j)).
  have [c [hc _]] := @real_total_dominated_integral R E Leb hLeb _ _ _ hM hA hLe.
  by exists c.
have [c hInt] := choice hComp.
have hOut i : exists b : R, Int (G i) b /\ `|b| <= c i.
  have hF0 x : ~ K x -> hom_comp (coord i) (D x) e = 0.
    by move=> hx; rewrite hom_compE hOff // linear0.
  have h := @giusti_8_1_smooth_difference_square R m (fun x => coord i (u x))
    (fun x => hom_comp (coord i) (D x)) (hC i) K e t (c i) ht hK hF0 (hInt i).
  have eG : (fun x => (t^-1 * (coord i (u (x+t*:e))-coord i (u x)))^+2) = G i.
    by apply: funext=> x; rewrite /G /difference_quotient_dir !ffunE.
  by rewrite eG in h.
have [b hb] := choice hOut.
have hAll F0 d : (forall i : 'I_k, Int (F0 i) (d i)) ->
    Int (fun x => \sum_(i < k) F0 i x) (\sum_(i < k) d i).
  exact: (@real_total_integral_big R E Leb hLeb 'I_k (index_enum 'I_k) F0 d
    (elliptic_zero_total_integral hLeb)).
have hSumC := hAll F c hInt.
have hSumB := hAll G b (fun i => (hb i).1).
have eF : (fun x => \sum_(i < k) F i x) = fun x => (NY (D x e))^+2.
  by apply: funext=> x; rewrite eNorm.
have eG : (fun x => \sum_(i < k) G i x) =
    fun x => (NY (difference_quotient_dir u e t x))^+2.
  by apply: funext=> x; rewrite eNorm.
rewrite eF in hSumC.
rewrite eG in hSumB.
have eC := EFin_inj (measure_integral_unique hSumC hA).
exists (\sum_(i < k) b i); split=> //.
rewrite -eC.
apply: le_trans (ler_norm_sum _ _ _) _.
exact: ler_sum (fun i _ => (hb i).2).
Qed.
End VectorDifferenceSquare.
