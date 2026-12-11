(** Giusti (2003), equations (10.11)–(10.12). The mixed
    entries having a normal first index equal their transposes.
    Counting these entries adds at most one tangential moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerProductUP FiniteCoordinates
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import BoundaryTangentialGradientMoment BoundaryNormalSecondEstimate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianMixedMoment.
Variables (R : realType) (E : choiceType) (n k : nat).
Local Notation Y := (R_n R k).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable W : 'I_n.+1 -> 'I_n.+1 -> E -> Y.
Variable V : 'I_n -> 'I_n.+1 -> 'I_k -> E -> R.
Local Notation P x := (\sum_(s < n) \sum_(l < n.+1) \sum_(b < k) (V s l b x)^+2).
Local Notation C x := (\sum_(s < n) \sum_(b < k) (V s ord0 b x)^+2).
Local Notation Q := (@giusti_10_3_tangential_second_square R E n k W).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_10_3_expand_tangential_hessian_moment t :
  (forall s l b x, W (lift ord0 s) l x b = V s l b x) ->
  (forall s b x, W ord0 (lift ord0 s) x b = V s ord0 b x) ->
  (forall s b, LP (V s ord0 b)) ->
  I (fun x => P x) t ->
  exists a, I Q a /\ 0 <= a <= 2*t.
Proof.
move=> hV hMixed hLP hT.
pose J := [the finType of ('I_n * 'I_k)%type].
pose g j := V (j : J).1 ord0 j.2.
pose K := \sum_(j : J) `|N (g j)|.
have hK : 0 <= K by apply: sumr_ge0=> j _; exact: normr_ge0.
have hG j : LP (g j) /\ N (g j) <= K.
  split; first exact: hLP.
  apply: le_trans (ler_norm _) _.
  rewrite /K (bigD1 j) //= lerDl.
  by apply: sumr_ge0=> l _; exact: normr_ge0.
have [r [hr hR]] := @giusti_10_3_finite_quadratic_moment R E J mu hm g K hK hG.
have eR : (fun x => \sum_(j : J) (g j x)^+2) = fun x => C x.
  by apply: funext=> x; rewrite pair_bigA.
rewrite eR in hr.
have hDom x : `|C x| <= P x.
  rewrite ger0_norm; last by apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: sqr_ge0.
  apply: ler_sum=> s _.
  rewrite [\sum_(l < n.+1) _]big_ord_recl /= lerDl.
  by apply: sumr_ge0=> i _; apply: sumr_ge0=> j _; exact: sqr_ge0.
have [r' [hr' hR']] := @real_total_dominated_integral R E mu hm _ _ _ hr.1 hT hDom.
have er := EFin_inj (measure_integral_unique hr' hr).
rewrite er in hR'.
have eQ : Q = fun x => C x+P x.
  apply: funext=> x.
  rewrite /giusti_10_3_tangential_second_square big_ord_recl /=.
  congr (_+_).
  - rewrite big_ord_recl /=.
    rewrite big1 ?add0r; last by move=> b _.
    apply: eq_bigr=> s _.
    apply: eq_bigr=> b _.
    by rewrite ?eqxx ?lift_eqF ?andbF hMixed.
  apply: eq_bigr=> s _.
  apply: eq_bigr=> l _.
  apply: eq_bigr=> b _.
  by rewrite ?lift_eqF hV.
have hI := real_total_integral_add hm hr hT.
rewrite -eQ in hI.
have h0 := @total_integral_nonnegative R E mu _ _ hm
  (@giusti_10_3_tangential_second_square_nonnegative R E n k W) hI.
exists (r+t); split=> //.
have h0R : 0 <= r+t by move: h0; rewrite lee_fin.
have hrB := le_trans (ler_norm r) hR'.
have e2 : 2*t = t+t by ring.
by rewrite h0R e2; exact: lerD hrB (lexx t).
Qed.
End BoundaryHessianMixedMoment.
