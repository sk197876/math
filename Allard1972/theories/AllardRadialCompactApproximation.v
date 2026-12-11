(** Allard (1972), proof of 5.1(1), p. 445.
    Approximate continuous compact radial profiles
    by smooth ones with a common compact support,
    using scalar coordinates and Federer 4.1.5. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  EuclideanOneCoordinate EuclideanOneNormDifferential EuclideanScalarCurveEmbedding
  RealMetricBackground ScalarNormExtendedEmbedding ScalarApproximateTargetTopology NormMetric NormMetricScaleContinuity
  RealNormUP NormOpenDomainLaws NormRegularity NormClassZeroWhole SmoothCompactSet
  Distributions SmoothTestSpaces SmoothTestEvaluation ScalarNormMetricCompleteness
  CompactSupportFunctionUP CompactSupportFunctionLattice CompactContinuousTestApproximation
  CompactUniformApproximationUP MeasureUP MeasureBasic RadonMeasureUP.
From Allard Require Import AllardRadialTestProfiles AllardWeakTopology AllardRadialCompactError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialCompactApproximation.
Variable R : realType.
Local Notation E := (R_n R 1).
Local Notation P := (@euclidean_inner_productP R 1).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation XN := (real_norm_metric_space hN).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation U := (@setT E).
Local Notation hU := (fun x : E => fun _ : True => norm_full_domain_interior N x).
Local Notation ES := (@distribution_smooth_space R E R^o N NS hN hS U hU).
Local Notation ev := (@distribution_smooth_value R E R^o N NS hN hS U hU).
Local Notation hE := (@distribution_smooth_laws R E R^o N NS hN hS U hU).
Local Notation value := (smooth_test_value hE).

Theorem allard_radial_compact_smooth_approximation (theta : S -> R) :
  KC theta -> exists C : set S, exists d : R, exists f : R -> S -> R,
    [ /\ compact C, 0 < d,
      (forall r : R, 0 < r -> norm_class_all_orders hS hS setT (f r) /\ KC (f r)),
      (forall r : R, 0 < r -> r < d -> forall t, ~ C t -> f r t = 0) &
      forall eta : R, 0 < eta -> exists u : R, 0 < u /\
        forall r : R, 0 < r -> r < u -> forall t, `|f r t-theta t| < eta ].
Proof.
move=> compact_theta.
have continuous_e : continuous (e : S -> XN).
  apply: (@metric_fixed_lipschitz_continuous R S XN e 1 ler01)=> u v.
  by rewrite real_norm_metric_distanceE -inner_metric_distanceE euclidean_one_scalar_isometry mul1r.
have continuous_p : continuous (p : XN -> S).
  apply: (@metric_fixed_lipschitz_continuous R XN S p 1 ler01)=> u v.
  by rewrite -euclidean_one_scalar_isometry !euclidean_one_projectK real_norm_metric_distanceE
    -inner_metric_distanceE mul1r.
pose K := (e : S -> XN) @` real_function_support theta.
have compact_K : compact K := continuous_compact (continuous_subspaceT continuous_e) compact_theta.2.
pose C0 := @Build_smooth_compact_set R E N hN U K (fun _ _ => Logic.I) compact_K.
pose w (x : E) := (theta (p x) : R^o).
have continuous_w : continuous (fun x : XN => (w x : real_norm_metric_space hS)).
  move=> x.
  have on_line := continuous_comp (@continuous_p x) (compact_theta.1 (p x)).
  exact: (continuous_comp on_line (@real_scalar_norm_identity_continuous R (theta (p x)))).
have class_w := @norm_continuous_whole_class_zero R E R^o N NS hN hS w continuous_w.
have off_K x : ~ K x -> w x = 0.
  move=> outside; apply: (@real_function_zero_off_support R S theta (p x))=> inside.
  by apply: outside; exists (p x); rewrite // euclidean_one_projectK.
have [F [C [compact_C [_ [d [positive_d [off_C uniform]]]]]]] :=
  @compact_continuous_test_approximation_exists R 1 R^o NS hS
    (@scalar_norm_metric_complete R) U hU ES ev hE C0 w class_w off_K.
exists ((p : XN -> S) @` C), d, (fun r t => value (F r) (e t)); split.
- exact: continuous_compact (continuous_subspaceT continuous_p) compact_C.
- exact: positive_d.
- move=> r _.
  by have [smooth_f compact_f _ _] := allard_radial_profile_of_test (F r); split.
- move=> r r0 r_d t outside.
  apply: (@off_C r r0 r_d (e t))=> inside.
  by apply: outside; exists (e t); rewrite // euclidean_one_embedK.
- move=> eta eta0; have [u [positive_u close]] := uniform eta eta0.
  exists u; split; first exact: positive_u.
  move=> r r0 r_u t; have h := close r r0 r_u (e t).
  by rewrite /w euclidean_one_embedK in h.
Qed.

Theorem allard_radial_extend_compact_signed_identity (I : finType)
    (beta : I -> set S -> \bar R) (c : I -> R) :
  (forall i, is_measure (beta i)) -> (forall i, is_radon_measure (beta i)) ->
  (forall theta : S -> R, norm_class_all_orders hS hS setT theta -> KC theta ->
    \sum_i c i * radon_value (beta i) theta = 0) ->
  forall theta : S -> R, KC theta -> \sum_i c i * radon_value (beta i) theta = 0.
Proof.
move=> measure_beta radon_beta smooth_identity theta compact_theta.
have [C [d [f [compact_C d0 smooth_f off_C close]]]] := allard_radial_compact_smooth_approximation compact_theta.
pose K := C `|` real_function_support theta.
have compact_K : compact K := compactU compact_C compact_theta.2.
pose mass i := fine (beta i K).
pose M := \sum_i `|c i| * mass i.
have M0 : 0 <= M.
  by apply: sumr_ge0=> i _; apply: mulr_ge0 (normr_ge0 _)
    (fine_ge0 (measure_nonnegative (measure_beta i) K)).
pose q := \sum_i c i * radon_value (beta i) theta.
case: (eqVneq q 0)=> // nonzero_q.
have q0 : 0 < `|q| by rewrite normr_gt0.
have M1 : 0 < M+1 by lra.
pose eta := `|q|/(M+1).
have eta0 : 0 < eta by rewrite /eta divr_gt0.
have [u [u0 uniform]] := close eta eta0.
pose r := Num.min d u / 2.
have min0 : 0 < Num.min d u by rewrite lt_min d0 u0.
have r0 : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have small_r : r < Num.min d u.
  rewrite /r ltr_pdivrMr ?ltr0n //.
  by rewrite -{1}(mulr1 (Num.min d u)) ltr_pM2l ?ltr1n.
have /andP [r_d r_u] : (r < d) && (r < u) by move: small_r; rewrite lt_min.
have [smooth_r compact_r] := smooth_f r r0.
pose g t := theta t-f r t.
have compact_g : KC g.
  split.
  - move=> t; exact: (@continuousB R R^o S theta (f r) t (compact_theta.1 t) (compact_r.1 t)).
  - by apply: (@compact_support_binary_operation R S theta (f r) g compact_theta.2 compact_r.2)=> t h h'; rewrite /g h h' subrr.
have small_g t : `|g t| <= eta.
  rewrite /g -normrN opprB.
  exact: ltW (uniform r r0 r_u t).
have off_g t : ~ K t -> g t = 0.
  move=> outside; rewrite /g (off_C r r0 r_d t) ?subr0.
  - by apply: real_function_zero_off_support=> h; apply: outside; right.
  - by move=> h; apply: outside; left.
have value_g i : radon_value (beta i) g = radon_value (beta i) theta-radon_value (beta i) (f r).
  have hg : g = (fun t => theta t + (-1 : R)*f r t).
    by apply: funext=> t; rewrite /g mulN1r.
  have negative_r := compactly_supported_real_scale (-1 : R) compact_r.
  by rewrite hg (@radon_value_add R S (beta i) theta _ (measure_beta i) (radon_beta i) compact_theta negative_r)
    (@radon_value_scale R S (beta i) (-1) (f r) (measure_beta i) (radon_beta i) compact_r) mulN1r.
have zero_r := smooth_identity (f r) smooth_r compact_r.
have same : (\sum_i c i * radon_value (beta i) g) = q.
  transitivity (\sum_i (c i * radon_value (beta i) theta - c i * radon_value (beta i) (f r))).
  - by apply: eq_bigr=> i _; rewrite value_g mulrBr.
  - by rewrite sumrB /q zero_r subr0.
have bound : `|q| <= eta*M.
  rewrite -same /M big_distrr.
  apply: le_trans (ler_norm_sum _ _ _) _.
  apply: ler_sum=> i _; rewrite normrM.
  change (`|c i| * `|radon_value (beta i) g| <= eta*(`|c i|*mass i)).
  have -> : eta*(`|c i|*mass i) = `|c i|*(eta*mass i) by ring.
  apply: ler_wpM2l; first exact: normr_ge0.
  exact: (@allard_radon_compact_value_bound R S (beta i) K g eta (measure_beta i) (radon_beta i)
    compact_K compact_g (ltW eta0) small_g off_g).
have strict : eta*M < `|q|.
  have -> : `|q| = eta*(M+1) by rewrite /eta divfK ?gt_eqF.
  by rewrite ltr_pM2l // ltrDl ltr01.
by move: (lt_le_trans strict bound); rewrite ltxx.
Qed.

End RadialCompactApproximation.
