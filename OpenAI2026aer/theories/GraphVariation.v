(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Vertical variations and the derivative of the area integrand. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.
From Federer Require Import ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace InnerProductLaws EuclideanBlockCoordinates EuclideanBlockLinear
  EuclideanBlockLinearMaps ParametricAreaIntegrand NonparametricAreaIntegrand
  NormCoordinateTangent TangentConeUP EuclideanLinearJacobian HomInner.
From Allard Require Import AllardHomInnerProduct AllardFiniteTangentProjector
  AllardOrthogonalProjectors AllardFirstVariation.
From Menne2012 Require Import GraphVariationWeightedTrace.
From MK2 Require Import AreaIntegrand AreaIntegrandGraph DecayComparisonJacobian.
From OpenAI2026aer Require Import ShapeTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphVariation.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation RN d := (real_norm_metric_space (GN d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation adj := euclidean_rectangular_adjoint.
Variables (S W : set (X n)) (A : set (X m)) (T : GA)
  (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (psi : E m -> E n).
Hypotheses (frame : mk2_8_2_projections T p q)
  (chart : is_norm_coordinate_system (GN n) (GN m) S W A p psi 2%N).
Local Notation j := (adj p).
Local Notation i := (adj q).
Local Notation f := (fun x : X m => q (psi x)).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation Phi := (@mk2_7_2_area_integrand R m l).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation first := (@euclidean_first_block_map R m l).
Local Notation last := (@euclidean_last_block_map R m l).
Local Notation inj1 := (@euclidean_first_injection_map R m l).
Local Notation inj2 := (@euclidean_last_injection_map R m l).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation ip := (hom_inner (IP n) (IP n) (@coordinate_basisP R n)).

(** Source for [aer_graph_jacobian]: blueprint ce:constancy,
    the volume factor in orthogonal coordinates. Use the isometry
    calculation of Kolasiński, Lemma 9.13. *)
Lemma aer_graph_jacobian (L : H) :
  J (j + hom_comp i L) = Phi L.
Proof.
have [uj [ui [perp _]]] := mk2_9_2_comparison_frame frame.
pose C := hom_comp j first + hom_comp i last.
have pair : is_orthogonal_map (P n) (P n) (hom_as_linear C).
  move=> z w; rewrite !hom_as_linearE /C !hom_addE !hom_compE.
  rewrite (bilDl (inner_bilinear (IP n))) !(bilDr (inner_bilinear (IP n))).
  rewrite (inner_symmetric (IP n) (i (last z)) (j (first w))) !perp addr0 add0r.
  have hor : P n (j (first z)) (j (first w)) = P m (first z) (first w) := uj _ _.
  have ver : P n (i (last z)) (i (last w)) = P l (last z) (last w) := ui _ _.
  rewrite hor ver.
  have split x : @euclidean_block_join R m l (first x, last x) = x := euclidean_block_splitK x.
  have dot := @euclidean_block_join_inner R m l (first z, last z) (first w, last w).
  by rewrite !split in dot.
have matrix : hom_comp C (inj1 + hom_comp inj2 L) = j + hom_comp i L.
  apply: hom_ext=> y; rewrite /C !hom_compE !hom_addE !hom_compE.
  rewrite (linD (hom_linear first)) (linD (hom_linear last)) ?hom_compE.
  change (j (@euclidean_first_block R m l (@euclidean_first_injection R m l y) +
      @euclidean_first_block R m l (@euclidean_last_injection R m l (L y))) +
    i (@euclidean_last_block R m l (@euclidean_first_injection R m l y) +
      @euclidean_last_block R m l (@euclidean_last_injection R m l (L y))) = j y+i (L y)).
  by rewrite euclidean_first_block_injectionK euclidean_last_block_injectionK
    euclidean_first_block_last_injection euclidean_last_block_first_injection addr0 add0r.
by rewrite -matrix mk2_9_13_comparison_jacobian_orthogonal_image // mk2_7_3_area_graph_jacobian.
Qed.

(** Source for [aer_graph_differential]: blueprint ce:constancy,
    first paragraph, and Federer (1969), 3.1.22, p. 236. *)
Lemma aer_graph_differential (x : X m) (M : Hom (E m) (E n)) :
  A x -> has_norm_differential (N m) (N n) A psi x M ->
  M = j + hom_comp i (D A f x) /\ norm_tangent_cone (N n) S (psi x) = range M.
Proof.
move=> ax dm.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n _ (@coordinate_basisP R n) p.
have bq := @norm_finite_linear_bounded R (E n) (E l) (N n) (N l) (GN n) (GN l)
  n _ (@coordinate_basisP R n) q.
have dp := @norm_differential_linear R (E n) (E m) (N n) (N m) (GN n) (GN m) W (psi x) p
  (norm_class_continuous (norm_coordinate_class_forward chart) wy).1 bp.
have d : has_norm_differential (N m) (N n) A psi (p (psi x)) M.
  by rewrite (norm_coordinate_cancel chart ax).
have [inv [_ tangent]] := norm_coordinate_tangent_inverse chart sy wy dp d.
split=> //.
have df := @norm_differential_postcompose R (E m) (E n) (E l)
  (N m) (N n) (N l) (GN m) A psi x M q dm bq.
rewrite (current_map_differential_unique df).
apply: hom_ext=> v; rewrite hom_addE !hom_compE.
by move: ((mk2_9_2_comparison_frame frame).2.2.2.1 (M v)); rewrite inv.
Qed.
(** Source for [aer_graph_variation]: blueprint ce:constancy,
    last paragraph. Apply Menne (2012), 2.6, with one sheet, to
    the differential of a vertical variation. *)
Theorem aer_graph_variation
    (x : X m) (M : Hom (E m) (E n)) (F : Hom H R^o)
    (Dg : E n -> Hom (E n) (E n)) (L : H) :
  @is_euclidean_submanifold R n m 2 S -> A x ->
  has_norm_differential (N m) (N n) A psi x M ->
  has_norm_differential NH (fun z : R^o => `|z|) setT Phi (D A f x) F ->
  Dg (psi x) = hom_comp i (hom_comp L p) ->
  ip (Dg (psi x)) (tau (psi x)) * J M = F L.
Proof.
move=> surface ax dm df test.
have [matrix tangent] := aer_graph_differential ax dm.
have sy := (norm_coordinate_backward_membership chart ax).1.
pose T0 := aer_tangent_plane surface sy.
have [_ [Z [tz pr]]] :=
  @allard_finite_tangent_projector_specification R n m S 2%N (psi x) isT surface sy.
have fixed v : (set_val T0 : Hom (E n) (E n)) v = v <->
    exists u, (j + hom_comp i (D A f x)) u = v.
  rewrite /T0 (aer_tangent_planeE surface sy) -matrix.
  have ran : (exists u, M u = v) = range M v.
    by apply/propext; split; [move=> [u e]; exists u|move=> [u _ e]; exists u].
  rewrite ran -tangent tz.
  split; first by move=> e; rewrite -e; exact: pr.1.
  move=> zv.
  have proj := @grassmann_projectionP R (E m) (E n) (P m) (P n) (IP m) (IP n) m
    (@coordinate_basis R m) (@coordinate_basisP R m) Z.
  rewrite (grassmann_projection_unique (IP n) pr proj).
  exact: (@grassmann_projection_fixed R (E m) (E n) (P m) (P n) (IP m) (IP n) m
    (@coordinate_basis R m) (@coordinate_basisP R m) Z v zv).
have area : has_norm_differential NH (fun z : R^o => `|z|) setT
    (nonparametric_integrand (@parametric_area_integrand R n m) (0:E n)) (D A f x) F.
  have eqn : nonparametric_integrand (@parametric_area_integrand R n m) (0:E n) = Phi.
    by apply: funext=> u; exact: mk2_7_3_area_nonparametric.
  by rewrite eqn.
have [pp [qq [pq _]]] := (mk2_9_2_comparison_frame frame).2.2.2.2.
have eval := @menne2012_2_6_graph_variation_integrand R m l n p q (D A f x) L Dg
  (psi x,T0) NH F pp qq pq fixed test (inner_norm_real_norm hH) area.
rewrite (mk2_7_3_area_nonparametric (0:E n)) in eval.
change (Phi (D A f x) * ip (Dg (psi x)) (tau (psi x)) = F L) in eval.
by rewrite matrix aer_graph_jacobian mulrC.
Qed.
End GraphVariation.
