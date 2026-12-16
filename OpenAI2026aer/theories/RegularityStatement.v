(** OpenAI (2026), introduction and Theorem 1.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground FiniteInnerSmoothSubmanifoldUP
  OrthonormalFamilies HausdorffMeasure MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardCompactnessStatement AllardLocalFirstVariation
  AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardOrthogonalProjectors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RegularityStatement.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L U := (@metric_subset R G (pi @^-1` U)).

(** Source for [aer_is_smooth_minimal_submanifold]: the regular point
    definition in OpenAI (2026), introduction, and the trace formula of
    Allard (1972), 2.5(2)–(3), p. 423. *)
Definition aer_is_smooth_minimal_submanifold (S : set X) : Prop :=
  @is_euclidean_smooth_submanifold R n m S /\
  forall x, S x ->
    exists (b : E -> E -> E) (e : 'I_m -> E),
      [ /\ @is_local_second_fundamental_form R n S x b,
      orthonormal_family (@euclidean_inner_product R n) e,
      @allard_finite_tangent_projector R n m S x = frame_projector hP e &
      \sum_i b (e i) (e i) = 0 ].

Variable U : set X.
Variable V : set (L U) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).

(** Source for [aer_regular_points]: the regular point definition in
    OpenAI (2026), introduction. The equality tests all subsets of the
    Grassmann bundle over the open neighbourhood W. *)
Definition aer_regular_points : set X :=
  [set x | U x /\ measure_support weight x /\
    exists (W S : set X) (q : nat),
      [ /\ open W /\ W `<=` U, S `<=` W /\ S x,
        (0 < q)%N, aer_is_smooth_minimal_submanifold S &
        forall A : set (L U), A `<=` [set z : L U | W (pi (set_val z))] ->
          V A = ((q%:R : R)%:E * @set_varifold R n m S (set_val @` A))%E ] ].

(** Source for [aer_singular_points]: the singular set definition in
    OpenAI (2026), introduction. The support is taken relative to U. *)
Definition aer_singular_points : set X :=
  (U `&` measure_support weight) `\` aer_regular_points.
End RegularityStatement.

(** Source for [aer_theorem_1_1_statement]: OpenAI (2026), Theorem 1.1.
    The ambient dimension n is greater than the positive dimension m. *)
Definition aer_theorem_1_1_statement : Prop :=
  forall (R : realType) (n m : nat)
    (U : set (inner_metric_space (@euclidean_inner_productP R n)))
    (V : set (@metric_subset R (grassmann_bundle R n m)
      ((@grassmann_bundle_point R n m) @^-1` U)) -> \bar R),
    (0 < m < n)%N -> open U -> is_local_integral_varifold V ->
    @allard_local_total_first_variation R n m U V U = 0%E ->
    hausdorff_measure m (@aer_singular_points R n m U V) = 0%E.
