(** MK2, Lemma 7.6. A length supported in the half ball
    has the same finite Lebesgue norm after extension by zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality RestrictedIntegralIdentity
  RestrictedApproximateTangent RealSubsetIntegralGraph SummableRealFunctionUP
  FiniteLpLowerLimitFiniteness TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP RealPower.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffNormLocality.
Variables (R : realType) (T : choiceType) (Leb : set T -> \bar R).
Hypothesis hLeb : is_measure Leb.
Variables (B U : set T) (f : T -> R) (p : R).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W := (total_scalar_lp (mu W) p%:E).
Local Notation N W := (finite_total_scalar_lp_norm (mu W) p%:E).

Lemma mk2_7_6_cutoff_norm_on_support :
  0 < p -> measure_measurable Leb B -> B `<=` U ->
  (forall x, 0 <= f x) -> (forall x, U x -> ~ B x -> f x=0) ->
  L U f -> L B f -> N U f=N B f.
Proof.
move=> hp hBM hBU hf0 hOff hU hB.
pose F x := real_power (f x) p.
have hI W : L W f -> is_measure_integral (mu W) (real_total_integrand F) (real_power (N W f) p)%:E.
  move=> hw.
  have h := @nonnegative_total_lp_power_integral R T (mu W) (hm W) p f hw hf0.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
have hEq : measure_restrict (mu U) B=mu B.
  rewrite measure_restrict_intersection.
  congr (measure_restrict Leb _); apply/seteqP; split=> x hx; first exact hx.2.
  exact (conj (hBU x hx) hx).
have hBm := @measure_restrict_measurable R T Leb U B hBM.
have hLoc : is_measure_integral (measure_restrict (mu U) B) (real_total_integrand F) (real_power (N B f) p)%:E.
  by rewrite hEq; exact: hI.
have hSub := (@restricted_integral_zero_extension_iff R T (mu U) (hm U) B _ _ hBm).1 hLoc.
pose G x := if pselect (B x) then F x else 0.
have hOn x : B x -> G x=F x by move=> hx; rewrite /G; case: pselect.
have hZero x : ~ B x -> G x=0 by move=> hx; rewrite /G; case: pselect.
have hGI := (@real_subset_integral_total R T (mu U) B F G _ hOn hZero).1 hSub.
have hLike : is_measure_integral (mu U) (real_total_integrand F) (real_power (N B f) p)%:E.
  apply: (@measure_integral_almost_equal R T (mu U) (hm U) _ _ _ hGI).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  exists (F x)%:E; rewrite !real_total_integrand_graph; split=> //.
  case: (pselect (B x))=> hy; first by rewrite hOn.
  by rewrite hZero // /F hOff // real_power_zero_base ?gt_eqF.
have e := EFin_inj (measure_integral_unique (hI U hU) hLike).
have hn W : L W f -> 0 <= N W f.
  move=> hf; exact (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm W) p%:E) hf).
by move: (congr1 (fun t => real_power t p^-1) e); rewrite !real_power_root_cancel ?hn ?ltW.
Qed.
End CutoffNormLocality.
