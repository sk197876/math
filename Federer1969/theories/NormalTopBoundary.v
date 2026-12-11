(** Federer (1969), 4.5.8, pp. 481-482: the boundary formula
    "(dT)(psi) = (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi) for
    psi in D^{n-1}(R^n)" and "clearly T is a locally normal current",
    for n = d + 1.  The limit passage is normal_top_boundary_from_cutoffs
    (NormalTopBoundaryAssembly.v); its hypotheses are supplied by the
    cutoff forms of NormalTopCutoffLifts.v and the finite identity of
    NormalTopCutoffIdentity.v.  Normality is
    normal_top_boundary_normal, applied to the current of
    federer_4_5_8_exists, which is the given T by
    federer_4_5_8_unique. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentCoefficientNorms MultivectorDualUP
  MultivectorDualSealed CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentBoundary CurrentTestExteriorDerivative CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP MeasureUP RadonMeasureUP
  MeasureIntegralUP SummableRealFunctionUP FunctionLatticeUP
  CompactSupportFunctionUP SmoothTestEvaluation DistributionVariationDomain
  CurrentZeroCovectorMaps
  NormalTopCutoff NormalTopCutoffBound NormalTopSlab NormalTopSlabForm
  NormalTopForms NormalTopStatement NormalTopFunctional
  NormalTopCoefficient NormalTopIntegrable NormalTopGauge NormalTopExists
  NormalTopPullbackField NormalTopBoundaryValue NormalTopBoundaryNormal
  NormalTopBoundaryAssembly NormalTopPullbackForm NormalTopCutoffDerivative
  NormalTopCutoffTests NormalTopCutoffLifts NormalTopCutoffIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopBoundary.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation DTd := (@current_test_space R h2 n setT hV d).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation Q S := (normal_top_lower_current S).
Local Notation pairing S phi :=
  (real_total_integrand (fun x : UT => ed 0 (normal_top_density (Q S) x)
    (zf (coef phi (p (set_val x)))))).

(** Source for [federer_4_5_8_boundary]: "furthermore (dT)(psi) =
    (dS)(Y_{n+1} ^ p^# psi) - S(DY_{n+1} ^ p^# psi) for psi in
    D^{n-1}(R^n)" and "clearly T is a locally normal current",
    Federer 4.5.8, pp. 481-482, for n = d + 1 (for n = 0 there is no
    psi).  Here T is the current of [federer_4_5_8_exists], and the two
    terms on the right are read as the integrals
    [normal_top_boundary_side] of <P1->, p^# psi> and <P2->, p^# psi>
    against ||P1|| and ||P2||, P1 = (dS) restricted Y_{n+1},
    P2 = S restricted DY_{n+1} (p^# psi has no compact support).  Direct
    formalisation. *)
Theorem federer_4_5_8_boundary (S : C n) (T : CB) :
  @is_locally_normal_current R h2 (n + 1) setT hU n S ->
  @normal_top_radon_hypotheses R h2 n S ->
  (forall phi : DT, is_measure_integral (normal_top_variation (Q S))
    (pairing S phi) (action T phi)%:E) ->
  (forall psi : DTd, action T (dtest psi) = normal_top_boundary_side S psi)
    /\ @is_locally_normal_current R h2 n setT hV n T.
Proof.
move=> hS hRadon hT.
have hdT (psi : DTd) : action T (dtest psi) = normal_top_boundary_side S psi.
  have [c0 [hc0 hbound]] := @normal_top_cutoff_differential_bound R.
  apply: (@normal_top_boundary_from_cutoffs R h2 d S hS hRadon T psi
    (@normal_top_lower_test R h2 d psi) (@normal_top_theta R h2 d psi)
    (@normal_top_omega R h2 d psi)
    (fun j x => normal_top_slab_cutoff j.+1 (set_val x))
    (@normal_top_cutoff_rate R h2 d) c0 hT hc0).
  - by move=> j x; have [_ _ ->] := normal_top_cutoff_test_values psi j x.
  - by move=> j x; have [-> _ _] := normal_top_cutoff_test_values psi j x.
  - by move=> j x; have [_ -> _] := normal_top_cutoff_test_values psi j x.
  - move=> j x; have /andP[h0 h1] := normal_top_cutoff_range j.+1
      (Y (set_val x)).
    by rewrite ger0_norm.
  - move=> x; have [J hJ] := normal_top_cutoff_eventually (Y (set_val x)).
    by exists J => j hj; apply: hJ; exact: leqW.
  - move=> j x; have [v [hv ->]] := normal_top_cutoff_rate_coefficient h2
      j x.
    by have [] := hbound j.+1 (Y (set_val x)) v (ltn0Sn j) hv.
  - move=> x; exists (Num.bound `|Y (set_val x)|) => j hj.
    have [v [hv ->]] := normal_top_cutoff_rate_coefficient h2 j x.
    have [_ hin _] := hbound j.+1 (Y (set_val x)) v (ltn0Sn j) hv.
    rewrite hin ?mulr0 //; apply: (lt_le_trans (archi_boundP (normr_ge0 _))).
    by rewrite ler_nat; exact: leqW.
  - by move=> j; exact: normal_top_cutoff_identity.
split; first exact: hdT.
have [T0 [hrep hT0]] := @federer_4_5_8_exists R h2 n S hS hRadon.
have <- : T0 = T by exact: federer_4_5_8_unique hT0 hT.
apply: (@normal_top_boundary_normal R h2 d S hS hRadon T0 hrep).
by rewrite (federer_4_5_8_unique hT0 hT).
Qed.

End NormalTopBoundary.
