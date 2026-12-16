(** Kolasiński, Theorem 10.8. The shear which subtracts the
    normal graph value straightens the graph. The shear and
    its inverse have class (k,alpha) by linear precomposition,
    postcomposition and addition. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormDifferentialUP NormDiffeomorphismUP NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions LipschitzUP.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

From Federer Require Import RealNormUP NormLinearIsomorphismTangent RegularityHolderCalculus
  RegularityOmegaHolder RegularityStatement EuclideanSubmanifoldUP FiniteCoordinates
  GrassmannSubspaces ModuleQuotient SubspaceCarrier SubspaceSums LinearInjectiveRank LinearGroupTopology.
From MK2 Require Import HolderLinearPrecomposition SupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHolderGraph.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation chart g := (fun x : X m => (j x+i (g x):X n)).
Local Notation graph g := (chart g @` setT).

Theorem mk2_10_8_holder_graph_is_submanifold (g : E m -> E l) (k : nat) (alpha : R) :
  mk2_8_2_projections S p q -> 0 < alpha <= 1 ->
  @is_holder_jet_class R m (E l) (@euclidean_inner_product R l) (IP l) setT g k alpha ->
  @mk2_is_holder_submanifold R n m (graph g) k alpha.
Proof.
move=> frame /andP[alpha0 alpha1] holder z Gz.
have [is_j [is_i [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x) = N m x := orthogonal_map_norm (IP m) (IP n) is_j x.
have norm_i y : N n (i y) = N l y := orthogonal_map_norm (IP l) (IP n) is_i y.
have bounded_p := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (hN n) (hN m)
  n _ (@coordinate_basisP R n) p.
have bounded_j := @norm_linear_isometry_bounded R (E m) (E n) (N m) (N n) j norm_j.
have bounded_i := @norm_linear_isometry_bounded R (E l) (E n) (N l) (N n) i norm_i.
have section_w x : p (chart g x) = x.
  by rewrite (linD (hom_linear p)) pj pi0 addr0.
have smooth_w : norm_class (hN m) (hN n) setT (chart g) k.
  apply: (@norm_class_add R (E m) (E n) (N m) (N n) (hN m) (hN n) setT j (fun x => i (g x)) k).
  - exact: (@norm_class_linear R (E m) (E n) (N m) (N n) (hN m) (hN n) setT j k
      (fun x _ => norm_full_domain_interior (N m) x) bounded_j).
  exact: (@norm_class_postcompose_linear R (E m) (E l) (E n) (N m) (N l) (N n)
    (hN m) (hN l) (hN n) setT g i k bounded_i holder.1).
pose flatten := @norm_section_shear R (E n) (E m) p j (chart g).
pose lift := @norm_section_shear_inverse R (E n) (E m) p j (chart g).
have diffeo := @norm_section_shear_diffeomorphism R (E n) (E m) (N n) (N m) (hN n) (hN m)
  p j bounded_p bounded_j pj setT (chart g) k smooth_w (fun x _ => section_w x).
have flatten_w x : flatten (chart g x) = j x.
  by rewrite /flatten /norm_section_shear section_w addrAC subrr add0r.
have image_eq : flatten @` graph g = j @` setT.
  apply/seteqP; split=> y.
  - by move=> [a [x _ <-] <-]; exists x; last rewrite flatten_w.
  by move=> [x _ <-]; exists (chart g x); [exists x|rewrite flatten_w].
have injective_j : injective j := can_inj pj.
have rank_j := @linear_injective_rank R (E m) (E n) m (@coordinate_basis R m) (@coordinate_basisP R m)
  n (@coordinate_basis R n) (@coordinate_basisP R n) j injective_j.
pose Z := @GrassmannSubspace R (E n) m (range_subspace (hom_as_linear j)) rank_j.
have full x : True -> norm_domain_interior (N n) setT x.
  move=> _; exact: norm_full_domain_interior.
exists setT,setT,flatten,lift,Z; split.
  constructor.
  - exact: full z I.
  - exact diffeo.
  by rewrite setIT image_eq; apply/seteqP; split=> w; [move=> [u _ <-]; split; first exists u|move=> [[u ->] _]; exists u].
have base_holder := @mk2_10_8_holder_precompose_linear R m n l p alpha alpha0 alpha1 bounded_p k g holder.
have height_holder := @regularity_holder_class_linear R n (E l) (E n) _ _ (IP l) (IP n) setT
  (fun x => g (p x)) i k alpha full alpha0 bounded_i base_holder.
have I_bound : norm_bounded_linear (N n) (N n) (hom_identity (E n)).
  exists 1; split; first exact ler01.
  by move=> x; rewrite hom_identityE mul1r.
have I_class : norm_class (hN n) (hN n) setT (fun x=>x) k.+1.
  exact: (@norm_class_linear R (E n) (E n) (N n) (N n) (hN n) (hN n) setT
    (hom_identity (E n)) k.+1 full I_bound).
have I_holder := @regularity_holder_class_of_class R n (E n) _ (IP n) setT (fun x=>x) k alpha full alpha0 alpha1 I_class.
have flatten_value x : x-i (g (p x))=flatten x.
  change (x-i (g (p x))=x+j (p x)-(j (p x)+i (g (p x)))).
  by rewrite [j (p x)+_]addrC opprD addrACA subrr addr0.
have lift_value x : x+i (g (p x))=lift x.
  change (x+i (g (p x))=x-j (p x)+(j (p x)+i (g (p x)))).
  by rewrite addrA subrK.
split.
  apply: (@regularity_holder_class_agree R n (E n) _ (IP n) setT
    (fun x => x-i (g (p x))) flatten k alpha full alpha0 (fun x _ => flatten_value x)).
  exact: (@regularity_holder_class_sub R n (E n) _ (IP n) setT _ _ k alpha full alpha0 alpha1 I_holder height_holder).
apply: (@regularity_holder_class_agree R n (E n) _ (IP n) setT
  (fun x => x+i (g (p x))) lift k alpha full alpha0 (fun x _ => lift_value x)).
exact: (@regularity_holder_class_add R n (E n) _ (IP n) setT _ _ k alpha full alpha0 I_holder height_holder).
Qed.

End ComparisonHolderGraph.
