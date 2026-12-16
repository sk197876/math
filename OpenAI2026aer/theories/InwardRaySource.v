(** OpenAI (2026), Lemma 8.1. The radial and angular derivatives of the primitive. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives TopologicalProductMaps
  NormMetricJointScale NormMetricContinuity RealDilationSlack.
From Allard Require Import AllardHomInnerProduct.
From OpenAI2026aer Require Import BundleCut ContactAction ContactInterval ContactDerivative
  ContactPrimitive InwardDirection InwardRescaling InwardRayIntegral InwardCollarDepth
  InwardCutoffProfile InwardRayWeight InwardRayBound InwardThinSource MeanCutoff
  RadialKernel RadialWeights.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRaySource.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).
Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Variables (p : nat) (r h : R).
Hypotheses (p3 : (3 <= p)%N) (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1).
Local Notation s := (fun x : V => N x^+2).
Local Notation depth := (aer_inward_depth r).
Local Notation thin := (aer_inward_thin p r h f).
Local Notation phi := (aer_phi p r).
Local Notation ball := [set x : V | s x < r^+2].
Local Notation ray := (@aer_inward_ray_integral R m).
Local Notation cap k C := (10*(2^+k*C)).

(** Source for [aer_inward_thin_bounds]: blueprint in:collar.
    The fixed profile gives a nonnegative splitting. *)
Lemma aer_inward_thin_bounds (t : R) :
  0 <= t -> 0 <= thin t <= phi t.
Proof.
move=> tn.
exact (@aer_inward_split_bounds R p r h f
  (aer_mean_range (aer_inward_profile_cut profile)) t tn).1.
Qed.

(** Source for [aer_inward_thin_active]: blueprint eq:in:thinmass.
    On the support of the thin part the outer cutoff is constant. *)
Lemma aer_inward_thin_active (t : R) :
  0 < thin t -> [ /\ 0 < depth t <= 4*h^+2, r^+2-t <= 16*h^+2*t &
    aer_inward_cut r h f t = 1 ].
Proof.
have cut := aer_inward_profile_cut profile.
exact (@aer_inward_thin_support R p r h f rp hp small (aer_mean_inner cut)
  (fun t hi => (aer_mean_outer cut hi).1) t
  (leq_trans (erefl true : (1 <= 3)%N) p3)).
Qed.

(** Source for [aer_inward_ray_size]: blueprint eq:in:radialfield.
    Only values in the open chart ball enter the estimate.
    This bound applies also to each angular derivative. *)
Lemma aer_inward_ray_size (k : nat) (C : R) (g : X -> line) (a : V -> R) (x : V) :
  0 <= C -> continuous g -> r^+2 <= 2*s x ->
  (forall t : R, 1 <= t <= 2 -> g (t*:x) = a (t*:x)*thin (s (t*:x))) ->
  (forall y, ball y -> `|a y| <= C) ->
  `|ray k g x| <= cap k C*h^+2* phi (s x) /\
  (h <= depth (s x) -> `|ray k g x| <= cap k C*h^+2*((4*h)^+p* phi (s x))).
Proof.
move=> cn cg high eqn bound.
have equal (u v : R) : u = v -> u <= v by move=> ->.
have cr := @aer_contact_fibre R line X _ x (@aer_inward_ray_continuous R m k g cg).
have two : 0 <= (2:R) by lra.
have support (t : R) (ht : 1 <= t <= 2) (nt : t^+k*g (t*:x) <> 0) :
    0 <= depth (t^+2*s x) <= 4*h^+2 /\
    `|t^+k*g (t*:x)| <= 2^+k * C* phi (t^+2*s x).
  have sq : s (t*:x) = t^+2*s x by rewrite !inner_norm_sqr (inner_scale_square hB).
  rewrite (eqn _ ht) -sq.
  have by0 := aer_inward_thin_bounds (sqr_ge0 (N (t*:x))).
  have active : 0 < thin (s (t*:x)).
    rewrite lt_neqAle (andP by0).1 andbT; apply/negP=> /eqP nil.
    by apply: nt; rewrite (eqn _ ht) -nil !mulr0.
  have [range _ _] := aer_inward_thin_active active.
  split; first exact (andb_true_intro (conj (ltW (andP range).1) (andP range).2)).
  have inside : ball (t*:x).
    rewrite /= ltNge; apply/negP=> hi.
    have pp := leq_trans (erefl true : (1 <= 3)%N) p3.
    by rewrite /aer_inward_thin (aer_phi_outside pp rp hi) mulr0 ltxx in active.
  have tn := le_trans ler01 (andP ht).1.
  have le := lerXn2r k tn two (andP ht).2.
  rewrite (mulrA (t^+k)) normrM (ger0_norm (ltW active))
    (normrM (t^+k)) (ger0_norm (exprn_ge0 k tn)).
  exact (ler_pM (mulr_ge0 (exprn_ge0 k tn) (normr_ge0 _)) (ltW active)
    (ler_pM (exprn_ge0 k tn) (normr_ge0 _) le (bound _ inside)) (andP by0).2).
have [main edge] := @aer_inward_integral_weight R p r (s x) h (2^+k * C) _
  rp (sqr_ge0 _) high hp (mulr_ge0 (exprn_ge0 k two) cn) cr support.
split.
- apply: (le_trans main); apply: equal; ring.
move=> lo; apply: (le_trans (edge lo)); apply: equal; ring.
Qed.

(** Source for [aer_inward_ray_source]: blueprint eq:in:radialfield.
    The radial derivative follows from the fundamental theorem of
    calculus. In the orthogonal directions only the coefficient
    of the radial weight is differentiated. *)
Theorem aer_inward_ray_source (k : nat) (C : R) (g : V -> R) (G : V -> H) :
  0 < C -> is_norm_class_one_field N abs ball g G ->
  (forall x, ball x -> `|g x| <= C /\ forall v, `|G x v| <= C/r*N v) ->
  exists J : V -> R, exists L : V -> H,
    is_norm_class_one_field N abs setT J L /\
    forall x, r^+2 <= 2*s x ->
    [ /\ k.+1%:R * J x + L x x = -(g x * thin (s x)),
      `|J x| <= cap k C*h^+2* phi (s x),
      (h <= depth (s x) -> `|J x| <= cap k C*h^+2*((4*h)^+p* phi (s x))) &
      forall v, B x v = 0 ->
        `|L x v| <= cap k.+1 C*h^+2* phi (s x)/r*N v ].
Proof.
move=> cp sg bound.
have equal (u v : R) : u = v -> u <= v by move=> ->.
pose b (x : V) := g x*thin (s x).
have [P [dp eval]] := @aer_inward_source R m f df M profile p r h p3 rp g G C cp sg bound.
have [L [dl law]] := @aer_inward_ray_differential R m k b P dp.
exists (ray k b),L; split=> // x high.
have cb : continuous (b : X -> line).
  move=> y; exact (@aer_scalar_continuous_at R m setT b y (norm_class_one_zero dp) I).
have [small0 edge] := @aer_inward_ray_size k C b g x (ltW cp) cb high
  (fun _ _ => erefl _) (fun y by0 => (bound y by0).1).
split=> //.
- rewrite law; apply: (@aer_inward_ray_radial R m k b P x dp).
  have far : r^+2 <= s (2*:x).
    rewrite inner_norm_sqr (inner_scale_square hB) -(inner_norm_sqr hB).
    apply: (le_trans high).
    apply: (ler_wpM2r (sqr_ge0 _)); lra.
  have pp := leq_trans (erefl true : (1 <= 3)%N) p3.
  by rewrite /b /aer_inward_thin (aer_phi_outside pp rp far) !mulr0.
move=> v orth.
rewrite law.
have cn := mulr_ge0 (ltW (divr_gt0 cp rp)) (inner_norm_nonnegative hB v).
have onray t (_ : 1 <= t <= 2) : P (t*:x) v = G (t*:x) v*thin (s (t*:x)).
  by apply: eval; rewrite (inner_scalel hB) orth mulr0.
have size := @aer_inward_ray_size k.+1 _ (fun y => P y v) (fun y => G y v) x cn
  (@aer_inward_direction_continuous R m b P dp v) high onray (fun y by0 => (bound _ by0).2 v).
apply: (le_trans size.1); apply: equal; ring.
Qed.
End InwardRaySource.
