(** Giusti (2003), section 10.2, equations (10.18) and (10.21).
    The gradient of a normal derivative is controlled by the gradients
    of the tangential derivatives at the same order. Commute the mixed
    entries and use the homogeneous equation for the remaining entry. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP Hom
  RegularityHomColumns ClassOneWeakHarmonic EllipticSystemForms EllipticSymbolOperator SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic EllipticFiniteTestIntegrals
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From Giusti2003 Require Import BoundaryNormalSecondEstimate BoundaryTangentialGradientMoment.
From Giusti2003 Require Import BoundaryHomogeneousNormalControl.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalGradientEnergy.
Variables (R : realType) (S : choiceType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation NS := (fun z : R^o => `|z|).
Variables (A : S_m H R^o 2) (c M : R).
Hypotheses (hM : 0 <= M) (hA : (symmetric_operator_norm GH.1 NS A <= M%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Variables (G : S -> H) (F : 'I_n -> S -> H) (W : 'I_m -> 'I_m -> S -> Y).
Local Notation coeff := (elliptic_coefficient A).
Local Notation Q := (@giusti_10_3_tangential_second_square R S n k W).
Local Notation w_count := (((n * k + n * m * k)%N)%:R : R).
Local Notation C := (c^-1*(k%:R*(w_count*M))).
Local Notation Fsum x := (\sum_(s < n) (NH (F s x))^+2).
Local Notation Fnormal x := (\sum_(s < n) (NY (F s x (e ord0)))^+2).
Local Notation homogeneous x := (forall j, \sum_(i < m) \sum_(l < m) \sum_(b < k)
    coeff i j l b * W i l x b = 0).

Lemma giusti_10_21_normal_gradient_square_control x :
  (forall l, W ord0 l x = G x (e l)) ->
  (forall s l, W (lift ord0 s) l x = F s x (e l)) ->
  (forall s, W ord0 (lift ord0 s) x = W (lift ord0 s) ord0 x) ->
  homogeneous x -> (NH (G x))^+2 <= (2*C^+2+1)*Fsum x.
Proof.
move=> hN hT hMixed hEq.
have eQ : Q x = Fnormal x+Fsum x.
  rewrite /giusti_10_3_tangential_second_square big_ord_recl /=.
  congr (_+_).
  - rewrite big_ord_recl /=.
    rewrite big1 ?add0r; last by move=> b _.
    apply: eq_bigr=> s _; rewrite inner_norm_sqr /euclidean_inner_product.
    by apply: eq_bigr=> b _; rewrite ?eqxx ?lift_eqF ?andbF hMixed hT expr2.
  apply: eq_bigr=> s _.
  rewrite elliptic_hom_norm_square; apply: eq_bigr=> l _.
  by apply: eq_bigr=> b _; rewrite ?lift_eqF hT.
have hTN : Fnormal x <= Fsum x.
  apply: ler_sum=> s _.
  rewrite (ler_sqr (inner_norm_nonnegative hY _) (inner_norm_nonnegative hH _)).
  exact: (@regularity_hom_column_le_norm R m k (F s x) ord0).
have eG : (NH (G x))^+2 = (NY (W ord0 ord0 x))^+2+Fnormal x.
  rewrite regularity_hom_norm_square_columns big_ord_recl -hN.
  congr (_+_).
  by apply: eq_bigr=> s _; rewrite -hN hMixed hT.
have h1 : Q x <= 2*Fsum x by rewrite eQ mulrC mulr_natr mulr2n; exact: lerD hTN (lexx _).
have h2 := @giusti_10_18_normal_entry_square_control R S n k A c M W hM hA hStrong x hEq.
rewrite eG.
apply: le_trans (lerD h2 hTN) _.
apply: le_trans (lerD (@ler_wpM2l R (C^+2) (sqr_ge0 _) _ _ h1) (lexx _)) _.
by have -> : (2*C^+2+1)*Fsum x = C^+2*(2*Fsum x)+Fsum x by ring.
Qed.

Variable mu : set S -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).

Theorem giusti_10_21_normal_gradient_energy_control (b : 'I_n -> R) :
  (forall x l, W ord0 l x = G x (e l)) ->
  (forall x s l, W (lift ord0 s) l x = F s x (e l)) ->
  (forall x s, W ord0 (lift ord0 s) x = W (lift ord0 s) ord0 x) ->
  measure_almost_everywhere mu [set x | homogeneous x] ->
  (forall l j, LP (fun x => G x (e l) j)) ->
  (forall s, Int (fun x => (NH (F s x))^+2) (b s)) ->
  exists d, Int (fun x => (NH (G x))^+2) d /\ d <= (2*C^+2+1)*(\sum_(s < n) b s).
Proof.
move=> hN hT hMixed hEq hG hF.
pose J := [the finType of ('I_m * 'I_k)%type].
pose Z (j : J) x := G x (e j.1) j.2.
pose a j := (finite_total_scalar_lp_norm mu (2:R)%:E (Z j))^+2.
have hAi j : Int (fun x => (Z j x)^+2) (a j).
  exact: (@giusti_10_3_scalar_lp_quadratic_moment R S mu hm (Z j) (hG j.1 j.2)).1.
have hAiSum := @elliptic_finite_test_integrals_sum R S mu hm J _ a hAi.
have e : (fun x => \sum_(j : J) (Z j x)^+2) = fun x => (NH (G x))^+2.
  by apply: funext=> x; rewrite elliptic_hom_norm_square /Z pair_bigA.
rewrite e in hAiSum.
have hI := @elliptic_finite_test_integrals_sum R S mu hm [the finType of 'I_n] _ b hF.
have hUp := @real_total_integral_scale R S mu hm _ _ (2*C^+2+1) hI.
exists (\sum_(j : J) a j); split=> //.
rewrite -lee_fin.
apply: (@measure_integral_monotone R S mu hm _ _ _ _ hAiSum hUp).
apply: (@measure_almost_everywhere_mono R S mu hm _ _ _ hEq)=> x hx.
exists ((NH (G x))^+2)%:E,((2*C^+2+1)*Fsum x)%:E.
rewrite !real_total_integrand_graph; split=> //; split=> //; rewrite lee_fin.
exact: (@giusti_10_21_normal_gradient_square_control x (hN x) (hT x) (hMixed x) hx).
Qed.
End BoundaryNormalGradientEnergy.
