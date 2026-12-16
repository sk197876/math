(** Kolasiński, Lemmas 9.13 and 9.17.
    Obtain the continuous graph projector and measurable ordinary
    differential from the smooth extension of a comparison solution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness FiniteCoordinates HomSpaceNormTopology EuclideanHomOperator
  RealNormUP NormMetric NormRegularity NormClassZeroTopology NormDifferentialUP FiniteNormCalculusTransport FiniteNormEquivalence
  EuclideanLebesgueDimensions MeasureRestriction MeasurableFunctionUP PartialFunctionBasic EllipticLocalMeasurability
  EuclideanRectangularAdjoint.
From Allard Require Import AllardGrassmann AllardVarifolds AllardProjectionSmooth.
From MK2 Require Import Section8LemmaSetting DecayComparisonTiltField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDifferentialField.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E k) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R k l).
Local Notation W := (inner_metric_space HP).
Local Notation NH := (inner_norm HP).
Local Notation GH := (inner_norm_real_norm HP).
Local Notation NO := (@euclidean_operator_norm R k l).
Local Notation GO := (@euclidean_operator_norm_is_norm R k l).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)) (v : E k -> E l).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation projection P := (set_val (P : GA) : Hom (E n) (E n)).
Local Notation tilt P := (fun z : GB => @euclidean_operator_norm R n n (projection z.2-projection (P (p z.1)))).

Theorem mk2_9_17_comparison_differential_field :
  mk2_8_2_projections T p q -> norm_class_all_orders (GN k) (GN l) setT v ->
  exists (Dv : X k -> W) (P : X k -> GA),
    [ /\ (forall x, has_norm_differential (N k) (N l) setT v x (Dv x)),
      (forall x y, projection (P x) y=y <-> range (j+hom_comp i (Dv x)) y),
      (forall A : set (X k), is_measure_measurable_function
         (measure_restrict (@euclidean_lebesgue_measure R k) A) (partial_function_total Dv)) &
      continuous (tilt P : GB -> R^o) /\ forall z, 0 <= tilt P z <= 1 ].
Proof.
move=> frame smooth_v.
have [Dv [smooth_D actual]] := @smooth_euclidean_raw_differential R k l setT v smooth_v.
have [d [basis basisP]] := @hom_space_finite_basis R (E k) (E l) k (@coordinate_basis R k)
  (@coordinate_basisP R k) l (@coordinate_basis R l) (@coordinate_basisP R l).
have hilbert := @norm_class_finite_norm_change R (E k) H (N k) (N k) NO NH (GN k) (GN k) GO GH
  k _ (@coordinate_basisP R k) d basis basisP setT Dv 0%N (smooth_D 0%N).
have class_D := norm_class_continuous hilbert.
have continuous_D : continuous (Dv : X k -> W).
  have source : continuous (fun x : X k => (x : real_norm_metric_space (GN k))).
    move=> x U hU; exact: ((inner_real_norm_same_nbhs (IP k) x U).2 hU).
  have target : continuous (fun x : real_norm_metric_space GH => (x : W)).
    move=> x U hU; exact: ((inner_real_norm_same_nbhs HP x U).1 hU).
  move=> x.
  have h := @norm_class_zero_continuous_at R (E k) H (N k) NH (GN k) GH setT Dv x class_D Logic.I.
  exact: continuous_comp (source x) (continuous_comp h (target (Dv x))).
have [P [fixed [continuous_tilt bound]]] := @mk2_9_17_comparison_tilt_field R k l T p q Dv frame continuous_D.
exists Dv, P; split=> //.
- by move=> x; exact: actual x Logic.I.
move=> A; exact: (@elliptic_restricted_continuous_field_measurable R k H _ HP setT A Dv
  (@subsetT (X k) A) class_D).
Qed.

End DecayComparisonDifferentialField.
