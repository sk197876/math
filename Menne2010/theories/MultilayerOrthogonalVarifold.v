(** Menne (2010), proof of Lemma 3.11, p. 384. The orthogonal
    alignment is a proper class-one immersion. Allard 3.2(1)
    gives the ordinary pushforward on the Grassmann bundle,
    since the tangential Jacobian is one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom EuclideanLinearMaps EuclideanRectangularAdjoint OrthogonalMaps OrthogonalInjectionSpaces HomeomorphismUP
  EquivariantPushforward MetricSubsetBackground MetricClosedBalls FiniteCoordinates HilbertFormCompactness
  NormOpenDomainLaws NormClassOneLinear NormFiniteLinearBound MeasureUP MeasurePushforward
  PushforwardIntegral MeasureIntegralGraphEquivalence MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionUP PartialFunctionPrecomposition RadonProperPushforward BorelFunctionUP BorelFunctionBasic
  RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardImageVarifoldUP AllardImageVarifoldMaps
  AllardImageVarifold AllardLocalVarifoldSimilarity.
From Menne2010 Require Import MultilayerOrthogonalPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOrthogonalVarifold.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Variable u : {linear E -> E}.
Local Notation L := (hom_of_linear u).
Local Notation uT := (euclidean_rectangular_adjoint L).
Local Notation DF := (fun _ : E => L).
Local Notation F := (fun x : X => (u x : X)).
Local Notation FG := (@image_bundle_map R n k u DF).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.

Lemma menne_3_11_orthogonal_homeomorphism :
  @is_homeomorphism_with_inverse X X F (fun y : X => (uT y : X)).
Proof.
have inverse_l : cancel u uT := @menne_3_11_orthogonal_adjoint_left_inverse R n u orthogonal_u.
have injective_u := can_inj inverse_l.
have inverse_r : cancel uT u.
  move=> y; have [x <-] := euclidean_injective_surjective injective_u y.
  by rewrite inverse_l.
have continuous_linear (A : Hom E E) : continuous (fun x : X => (A x : X)).
  have bounded := @norm_finite_linear_bounded R E E N N hN hN n _ (@coordinate_basisP R n) A.
  have class_A := @norm_class_one_linear_field R E E N N hN hN setT A
    (fun x _ => norm_full_domain_interior N x) bounded.
  exact: (@class_one_continuous R n (fun x => A x) (fun _ => A) class_A).
split.
- exact: (continuous_linear L).
- exact: (continuous_linear uT).
- exact: inverse_l.
- exact: inverse_r.
Qed.

Lemma menne_3_11_orthogonal_immersion : is_proper_class_one_immersion u DF.
Proof.
have bounded := @norm_finite_linear_bounded R E E N N hN hN n _ (@coordinate_basisP R n) L.
split.
- exact: (@norm_class_one_linear_field R E E N N hN hN setT L
    (fun x _ => norm_full_domain_interior N x) bounded).
- move=> x; exact: (can_inj (homeomorphism_left_inverse menne_3_11_orthogonal_homeomorphism)).
- exact: (homeomorphism_with_inverse_proper menne_3_11_orthogonal_homeomorphism).
Qed.

Theorem menne_3_11_orthogonal_pushforward (V : set GB -> \bar R) :
  is_varifold V -> image_varifold u DF V = measure_pushforward FG V.
Proof.
move=> is_V.
have immersion := menne_3_11_orthogonal_immersion.
have is_m := varifold_measure is_V.
have continuous_FG := @image_bundle_map_continuous R n k u DF
  (immersion_class_one immersion) (immersion_injective immersion).
have proper_FG := @image_bundle_map_proper R n k u DF
  (immersion_class_one immersion) (immersion_injective immersion) (immersion_proper immersion).
symmetry; apply: (@allard_3_2_1_unique R n k u DF V _ is_V immersion).
split.
- exact: (measure_pushforward_is_measure FG is_m).
- exact: (@proper_continuous_radon_pushforward R GB GB V is_m (varifold_radon is_V) FG
    (@metric_hausdorff R GB) (@grassmann_bundle_locally_compact R n k) continuous_FG proper_FG).
- move=> alpha borel_alpha value.
  have composition_borel : is_borel_function ((fun z : GB => alpha (FG z)) : GB -> real_line_metric R).
    exact: (@borel_function_composition GB GB (real_line_metric R) FG alpha
      (continuous_borel_function continuous_FG) borel_alpha).
  have measurable := varifold_borel_measurable is_V composition_borel.
  have graph z a : partial_function_graph (partial_function_precompose FG (real_total_integrand alpha)) z a <->
      partial_function_graph (real_total_integrand (fun w : GB => alpha (FG w) * image_bundle_jacobian DF w)) z a.
    change (partial_function_graph (real_total_integrand (fun w : GB => alpha (FG w))) z a <->
      partial_function_graph (real_total_integrand (fun w : GB => alpha (FG w) * image_bundle_jacobian DF w)) z a).
    by rewrite !real_total_integrand_graph /image_bundle_jacobian
      (@menne_3_11_orthogonal_tangent_jacobian R n k u orthogonal_u z.2) mulr1.
  have precomp_measurable : is_measure_measurable_function V
      (partial_function_precompose FG (real_total_integrand alpha)) by exact: measurable.
  rewrite -(measure_pushforward_integral_iff is_m precomp_measurable value).
  by split=> h; apply: (measure_integral_graph_equivalent _ h)=> z a; [exact: graph | exact: iff_sym (graph z a)].
Qed.

Corollary menne_3_11_orthogonal_weight (V : set GB -> \bar R) (A : set X) :
  is_varifold V -> varifold_weight (image_varifold u DF V) A = varifold_weight V (F @^-1` A).
Proof. by move=> is_V; rewrite menne_3_11_orthogonal_pushforward. Qed.

End MultilayerOrthogonalVarifold.
