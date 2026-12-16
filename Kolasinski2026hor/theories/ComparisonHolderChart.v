(** Santilli (2019), proof of Theorems 5.4 and 5.6, pp. 1043–1045.
    On a Lipschitz chart of the finite Hausdorff-measure set,
    pass the approximate models to the chart base and apply
    the class-(k,alpha) function agreement of Theorem 2.12. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness EuclideanRectangularAdjoint LipschitzUP LipschitzBasic
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP MeasurableFunctionUP PartialFunctionBasic
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanFullDensityCore
  EuclideanRectifiableNullImage LipschitzApproximatePartials NullLipschitzArea NormRegularity HausdorffLipschitzImages RestrictedFunctionMeasurability
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormHigherDifferentialUP.
From Isakov1987 Require Import HolderWhitneyExtension.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximateFunctionDifferentiability
  ApproximateValueMeasurability CountableHolderAgreement.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetRectifiability
  SetToFunctionHolderTangent.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHolderChart.
Variables (R : realType) (m l k : nat) (alpha : R).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation G f := (fun x : X m => (j x+i (f x):X n)).
Local Notation P := (fun z : X n => (p z : X m)).
Variables (A : set (X n)) (D : set (X m)) (g : X m -> X l).
Local Notation T z := (measure_approximate_tangent_cone (hN n) (measure_restrict H A) m z).
Local Notation transverse := ([set z : X n | forall w, T z w -> p w = 0 -> w = 0]).
Local Notation approximate := ([set z : X n | @santilli_3_8_at_dimension R n m k alpha A z]).
Local Notation Z i := (@ContinuousMultilinear.space R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i (E m) (E l) (N m) (N l) (hN m) (hN l)).

Theorem mk2_10_8_holder_cover_in_chart (Lip : R) :
  (0 < m)%N -> (0 < l)%N -> mk2_8_2_projections S p q ->
  0 < alpha < 1 -> measure_measurable H A -> (H A < +oo)%E -> measure_measurable L D ->
  is_metric_lipschitz_bound setT g Lip -> G g @` D `<=` A ->
  measure_almost_everywhere_on H (G g @` D) transverse ->
  measure_almost_everywhere_on H (G g @` D) approximate ->
  exists (u : nat -> E m -> E l) (J : nat -> X m -> Z k),
    (forall b, norm_class_higher (N m) (N l) (fun i => ev i) (fun i => ZN i) setT (u b) k) /\
    (forall b x, has_norm_higher_differential (N m) (fun i => ev i) (fun i => ZN i) setT (u b) k x (J b x)) /\
    (forall b, @isakov_2_holder_top_field R m (fun i => Z i) (fun i => ZN i) k (J b) alpha) /\
    H ((G g @` D) `\` (\bigcup_b (G (u b) @` setT))) = 0%E.
Proof.
move=> m0 l0 frame alpha_range measured_A finite_A measured_D lip_g contained ae_transverse ae_approximate.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have inverse x : P (G g x) = x.
  by rewrite (linD (hom_linear p)) pj pi0 addr0.
have lip_P : is_metric_lipschitz_bound setT P 1.
  split; first exact: (ler0n R 1).
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l S p q (mk2_8_2_projections_menne frame) (x-y)).1.
have pull_null (B : set (X n)) : H ((G g @` D) `\` B) = 0%E ->
    L (D `\` (G g @^-1` B)) = 0%E.
  move=> null_B.
  have zero := @null_hausdorff_lipschitz_image R (X n) (X m) P 1 m _ lip_P null_B.
  rewrite (euclidean_hausdorff_spherical_lebesgue _).1 in zero.
  apply: (measure_null_subset LM _ zero)=> x [Dx no_B].
  exists (G g x); last exact: inverse.
  by split; first exists x.
pose bad := (D `\` (G g @^-1` transverse)) `|` (D `\` (G g @^-1` approximate)).
have null_bad : L bad = 0%E.
  apply: measure_null_union; first exact LM.
  - exact: pull_null ae_transverse.
  exact: pull_null ae_approximate.
pose D' := D `\` bad.
have measured_D' := measure_measurable_difference LM measured_D (measure_null_measurable LM null_bad).
have [F [sub_F [null_F density_F]]] := euclidean_full_density_core_exists measured_D'.
have null_DF : L (D `\` F) = 0%E.
  have both := measure_null_union LM null_bad null_F.
  apply: (measure_null_subset LM _ both)=> x [Dx no_F].
  case: (pselect (bad x))=> bx; first by left.
  by right; split; first split.
have measured_F : measure_measurable L F.
  have same : F = D `\` (D `\` F).
    apply/seteqP; split=> x.
    - move=> Fx; have [Dx _] := sub_F x Fx.
      by split=> //; move=> [_ no_F].
    move=> [Dx no_out]; apply: contrapT=> not_F.
    by apply: no_out; split.
  have measured_bad := @measure_null_measurable R (X m) L LM (D `\` F) null_DF.
  rewrite {1}same.
  exact: (@measure_measurable_difference R (X m) L LM D (D `\` F) measured_D measured_bad).
have f_measured := euclidean_lipschitz_measurable (metric_lipschitz_of_bound lip_g).
have lip_F : is_metric_lipschitz_bound F g Lip.
  exact: metric_lipschitz_bound_restrict (fun _ _ => Logic.I) lip_g.
have graph_F : G g @` F `<=` A.
  by move=> z [x Fx <-]; apply: contained; exists x; have [Dx _] := sub_F x Fx.
have finite_F : (L F < +oo)%E.
  have recover : P @` (G g @` F)=F.
    apply/seteqP; split=> x.
    - move=> [z [y Fy <-] <-]; by rewrite inverse.
    by move=> Fx; exists (G g x); [exists x|exact: inverse].
  have bound := @hausdorff_lipschitz_image_bound R (X n) (X m) P 1 m lip_P (G g @` F).
  rewrite recover (euclidean_hausdorff_spherical_lebesgue _).1 expr1n mul1e in bound.
  exact: le_lt_trans (le_trans bound (measure_mono measure_H graph_F)) finite_A.
have order x : F x -> @santilli_2_3_approximately_differentiable R m l F g x k alpha.
  move=> Fx.
  have [Dx no_bad] := sub_F x Fx.
  have tr : transverse (G g x) by apply: contrapT=> no_tr; apply: no_bad; left; split.
  have ap : approximate (G g x) by apply: contrapT=> no_ap; apply: no_bad; right; split.
  exact: (@mk2_10_12_holder_approximate_differentiability_from_set R m l k S p q F A g x Lip alpha
    l0 alpha_range frame measured_F measured_A f_measured lip_F Fx graph_F ap tr
    (santilli_2_11_metric_zero_density (density_F x Fx))).
have g_meas_restricted := @measurable_function_for_restricted_measure R (X m) (X l) L LM F _ f_measured.
have [u [derivative [regular [actual [holder covers]]]]] := @santilli_2_12_countable_holder_agreement R m l k F g alpha
  m0 l0 alpha_range measured_F finite_F g_meas_restricted order.
exists u,derivative; split; first exact regular.
split; first exact actual.
split; first exact holder.
pose J := \bigcup_b [set x : X m | u b x = g x].
have null_X : L (D `\` J) = 0%E.
  apply: (measure_null_subset LM _ (measure_null_union LM null_DF covers))=> x [Dx no_J].
  case: (pselect (F x))=> Fx; first by right; split.
  by left; split.
have lip_G := mk2_9_15_sheet_chart_bound frame lip_g.
have null_Z := euclidean_lipschitz_null_image (metric_lipschitz_of_bound lip_G) null_X.
apply: (measure_null_subset measure_H _ null_Z)=> z [[x Dx <-] no_graph].
exists x=> //; split; first exact Dx.
move=> [b _ same]; apply: no_graph; exists b=> //.
by exists x=> //; rewrite same.
Qed.

End ComparisonHolderChart.
