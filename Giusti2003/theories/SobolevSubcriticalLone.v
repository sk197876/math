(** Giusti (2003), Theorem 3.7, p. 92, exponent p = 1.
    Multiply the one-coordinate primitive bounds and apply Gagliardo's
    integral inequality to the resulting product. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions FiniteCoordinates CompactSupportFunctionUP
  RealPower RealPowerNaturalHausdorff MeasureUP MeasureIntegralUP
  SummableRealFunctionUP EllipticGradientTestBound.
From Giusti2003 Require Import SobolevOmittedCoordinate SobolevGagliardo.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSubcriticalLone.
Variables (R : realType) (n : nat).
Local Notation m := (n.+2).
Local Notation s := ((n.+1)%:R : R).
Local Notation pStar := ((m%:R : R)/s).
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation hLeb n := (@euclidean_lebesgue_is_measure R n).
Local Notation K T := (@compactly_supported_continuous_functions R T).
Local Notation Int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation omit := (@giusti_3_3_omit_coordinate R n.+1).

Theorem giusti_3_7_lone_from_coordinate_marginals (u : E m -> R) (F : 'I_m -> E n.+1 -> R)
    (a G : R) (b : 'I_m -> R) :
  0 <= a -> 0 <= G -> (forall i, 0 <= b i <= G) ->
  Int (Leb m) (fun x => real_power `|u x| pStar) a ->
  (forall i, K (E n.+1) (fun x => real_power (F i x) s^-1)) ->
  (forall i x, 0 <= F i x) ->
  (forall i x, `|u x| <= F i (omit i x)) ->
  (forall i, Int (Leb n.+1) (F i) (b i)) ->
  real_power a pStar^-1 <= G.
Proof.
move=> ha hG hb hA hCK hf hBound hF.
have hs : 0 < s by rewrite ltr0n.
have hm : 0 < (m%:R : R) by rewrite ltr0n.
have hp : 0 < pStar := divr_gt0 hm hs.
pose c i x := real_power (F i x) s^-1.
have hc i x : 0 <= c i x := real_power_nonnegative _ _.
have hcI i : Int (Leb n.+1) (fun x => real_power (c i x) s) (b i).
  have he : (fun x => real_power (c i x) s) = F i.
    by apply: funext=> x; rewrite /c real_power_positive_iterate ?hf ?invr_gt0 // mulVf ?gt_eqF // real_power_one_exponent.
  by rewrite he.
have [d [hd /andP[_ hD]]] := @giusti_3_3_gagliardo_compact R n c b hCK hc hcI.
have he z : 0 <= z -> (real_power z s^-1)^+m = real_power z pStar.
  move=> hz; rewrite -real_power_natural_exponent ?real_power_nonnegative //.
  by rewrite real_power_positive_iterate ?invr_gt0 // mulrC.
have eMul z (hz : 0 <= z) : (\prod_(i < m) real_power z s^-1) = real_power z pStar.
  by rewrite prodr_const card_ord he.
have haD : a <= d.
  apply: (@elliptic_total_integral_le R (E m) (Leb m) (hLeb m) _ _ _ _ hA hd)=> x.
  rewrite -(eMul _ (normr_ge0 (u x))).
  apply: ler_prod=> i _; apply/andP; split; first exact: real_power_nonnegative.
  exact: (@real_power_monotone R _ _ s^-1 (normr_ge0 (u x)) (hBound i x) ltac:(by rewrite invr_gt0)).
have hMax : (\prod_(i < m) real_power (b i) s^-1) <= real_power G pStar.
  rewrite -(eMul G hG).
  apply: ler_prod=> i _; apply/andP; split; first exact: real_power_nonnegative.
  have [h0 h1] := andP (hb i).
  exact: (@real_power_monotone R _ _ s^-1 h0 h1 ltac:(by rewrite invr_gt0)).
have h := @real_power_monotone R a _ pStar^-1 ha (le_trans haD (le_trans hD hMax)) ltac:(by rewrite invr_gt0).
by rewrite real_power_root_cancel in h.
Qed.
End SobolevSubcriticalLone.
