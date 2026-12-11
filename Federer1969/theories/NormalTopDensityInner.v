(** Federer (1969), 4.5.8, p. 482: "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1}) =
    int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x".  The inner limit
    of the cutoff identity (step L2a of PROGRESS.md), n = d + 1: for
    L^n almost all y, <S,p,y>(b_(2^k) Y_{n+1}) -> <S,p,y>(Y_{n+1}) as
    k -> oo, by dominated convergence on the fibre (Federer 2.4.9,
    p. 85), with the majorant |Y_{n+1}|.  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingZero ExteriorGrading CurrentCoefficientNorms
  MultivectorDualUP RealFunctionalNormUP ContinuousDualUP
  CurrentMultivectorDual CurrentZeroCovectorMaps
  MultivectorDualSealed CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalCurrentsUP FlatCurrentsUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  SmoothTestSpaces SmoothTestEvaluation MapSliceDefinition MapSliceLocalFlat
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopSliceBasic
  NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopDensityTests SlicePropertiesIntegral MeasureIntegralUP
  PartialFunctionUP RealMetricBackground PartialFunctionBasic
  SummableRealFunctionUP NormalTopFunctional NormalTopIntegrable
  NormalTopSliceSupport NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  NormalisedCurrentSealed NormalTopHeightIntegral ExtendedRealOrderLimit
  RealEventuallyDominatedIntegralLimit MeasureIntegralBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityInner.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation Yf := (@normal_top_height_function R n).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).
Local Notation hDual0 :=
  (@current_multivector_continuous_dual R h2 (n + 1) 0).

(** Source for [normal_top_zero_pairing_bound]: |<Q->(x), c>| <= |c|
    for a 0-current Q representable by integration, since |Q->| = 1
    ||Q|| almost everywhere and |Q->(x)| <= 1 (Federer 4.1.5, p. 349,
    and 4.1.7, p. 358), as used for "<S,p,x>(Y_{n+1})", 4.5.8, p. 482.
    Supporting lemma. *)
Lemma normal_top_zero_pairing_bound (P : C 0) (hP : rep 0 P) x (c : R) :
  `|ed 0 (normal_top_density P x) (zf c)| <= `|c|.
Proof.
rewrite (normal_top_density_represented hP).
have hL := @NormalisedCurrent.laws R h2 (n + 1) 0 setT hU P hP.
apply: le_trans (real_functional_norm_bound
  (continuous_dual_norm_laws hDual0 _) (zf c)) _.
rewrite current_zero_form_coefficient_norm current_scalar_zero_form_inverse.
have h1 := normalised_distribution_density_unit_bound hL x.
by apply: le_trans (ler_wpM2r (normr_ge0 _) h1) _; rewrite mul1r.
Qed.

Variables (S : C n) (hS : lnormal S) (chi : DTZ n).
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).
Local Notation bY r := (fun x : UT =>
  normal_top_slab_cutoff r.+1 (set_val x) * Y (set_val x)).

(** Source for [normal_top_slice_cutoff_integral]: if f_chi(y) = 1,
    ||<S,p,y>|| vanishes off p^{-1}{y} and <S,p,y> is representable by
    integration, then <S,p,y>(b_(r+1) Y_{n+1}) =
    int <<S,p,y>->, b_(r+1) Y_{n+1}> d||<S,p,y>|| = <S,p,y>(beta_r),
    since beta_r = b_(r+1) Y_{n+1} (f_chi o p) on p^{-1}{y} (4.1.5,
    p. 349; 4.3.1, p. 437), in the proof of Federer 4.5.8, p. 482.
    Supplied proof detail. *)
Lemma normal_top_slice_cutoff_integral y (hR : rep 0 (Zy y)) r :
  var 0 (Zy y) hR [set x : UT | p (set_val x) <> y] = 0%E ->
  coef chi y = 1 ->
  is_measure_integral (normal_top_variation (Zy y))
    (real_total_integrand (fun x => ed 0 (normal_top_density (Zy y) x)
      (zf (bY r x))))
    (normal_top_extension (Zy y) (bY r))%:E.
Proof.
move=> hN hc.
have hI : is_measure_integral (normal_top_variation (Zy y))
    (real_total_integrand (fun x => ed 0 (normal_top_density (Zy y) x)
      (zf (bY r x)))) (actionX 0 (Zy y) (beta chi r))%:E.
  rewrite (normal_top_variation_represented hR).
  rewrite (normal_top_density_represented hR).
  have hBase := normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Zy y) hR).
  have hm := distribution_representation_measure hBase.
  apply: (slice_real_total_almost_integral hm _
    (distribution_representation_action hBase (beta chi r))).
  apply: (measure_null_subset hm _ hN) => x hx hpx; apply: hx.
  have [hv _] := @normal_top_density_test_values R h2 d chi r x.
  apply: congr1; apply: (etrans hv).
  by rewrite hpx hc mulr1.
by rewrite (normal_top_extension_value hI).
Qed.

(** Source for [normal_top_slice_cutoff_limit]: under the hypotheses
    of [normal_top_slice_cutoff_integral], if moreover the integrals
    ||<S,p,y>||(b_(2^k)(Y_{n+1}) |Y_{n+1}|) are at most M, then
    <S,p,y>(b_(2^k) Y_{n+1}) -> <S,p,y>(Y_{n+1}) = gamma(y) as k -> oo:
    dominated convergence (Federer 2.4.9, p. 85) with majorant
    |Y_{n+1}|, which is ||<S,p,y>|| summable, and b_(2^k)(t) = 1 for
    large k, in the proof of 4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_slice_cutoff_limit y (hR : rep 0 (Zy y)) (M : R) :
  (forall k, (measure_upper_integral (var 0 (Zy y) hR)
    (real_total_integrand (fun x : UT =>
      (normal_top_slab_cutoff (2 ^ k) (set_val x) *
        `|Y (set_val x)|)%R)) <= M%:E)%E) ->
  var 0 (Zy y) hR [set x : UT | p (set_val x) <> y] = 0%E ->
  coef chi y = 1 ->
  extended_order_limit
    (fun k => (normal_top_extension (Zy y) (bY (2 ^ k).-1))%:E)
    (normal_top_slice_height hL y)%:E.
Proof.
move=> hM hN hc.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU (Zy y) hR).
have hm := distribution_representation_measure hBase.
rewrite -(normal_top_variation_represented hR) in hm.
apply: (@real_eventually_dominated_known_integral_limit R UT _ hm
  (fun k x => ed 0 (normal_top_density (Zy y) x) (zf (bY (2 ^ k).-1 x)))
  (fun x => ed 0 (normal_top_density (Zy y) x) (zf (Yf x)))
  (fun x => `|Y (set_val x)|)).
- have [a ha] := @normal_top_height_abs_integral R h2 n (Zy y) hR M hM.
  by exists a; rewrite (normal_top_variation_represented hR).
- by move=> k; exact: normal_top_slice_cutoff_integral.
- exact: (@normal_top_height_pairing_integral R h2 n (Zy y) hR M hM).
- move=> k x; apply: le_trans (normal_top_zero_pairing_bound hR x _) _.
  rewrite normrM; have /andP[h0 h1] :=
    normal_top_cutoff_range (2 ^ k).-1.+1 (Y (set_val x)).
  rewrite /normal_top_slab_cutoff ger0_norm //.
  by apply: le_trans (ler_wpM2r (normr_ge0 _) h1) _; rewrite mul1r.
- move=> x; have [J hJ] := normal_top_cutoff_eventually (Y (set_val x)).
  exists J => k hk; rewrite prednK ?expn_gt0 //.
  rewrite /normal_top_slab_cutoff hJ ?mul1r //.
  exact: leq_trans hk (ltnW (ltn_expl k (isT : (1 < 2)%N))).
Qed.

End NormalTopDensityInner.
