(** OpenAI (2026), Lemma 8.1. A normal frame in a straightening chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormRegularity
  NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormOperatorNormUP NormRegularityDerivativeField NormClassOneLocalLipschitz
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanHomOperator EuclideanAdjoint
  AdjointLaws AlgebraUP EuclideanEndomorphismAlgebra EuclideanEndomorphismExponential.
From Federer Require Import NormDifferentialBilinearProduct NormDifferentialLocal
  NormDifferentialLinear NormBilinearDifferentialAlgebra NormBoundedBilinearUP
  EuclideanRectangularAdjoint CoareaAdjointBound InnerCauchy InnerNormInequalities
  InnerProductUP InnerProductLaws ContinuousOperatorUP.
From Federer Require Import ModuleQuotient SubspaceCarrier GrassmannSubspaces
  GrassmannHomogeneousSpace OrthogonalMaps OrthogonalBasisCriteria
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP NormDiffeomorphismUP
  EuclideanFrameComplementExistence EuclideanFrameComplementUP
  OsculatingOrthogonalFrame SubmanifoldCartanReferencePlane
  SubmanifoldCartanOrthogonalFrames NormRegularityLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCartan.
Variables (R : realType) (n m j : nat).
Local Notation c := (n-m)%N.
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation Z := (R_n R c).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R c).
Local Notation B := (@euclidean_inner_product R n).
Local Notation BZ := (@euclidean_inner_product R c).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation NZ := (inner_norm hZ).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GZ := (inner_norm_real_norm hZ).
Local Notation H := (Hom Z Z).
Local Notation ZV := (Hom Z V).
Local Notation O := (@euclidean_operator_norm R c c).
Local Notation G := (@euclidean_operator_norm_is_norm R c c).
Local Notation oz := (@euclidean_operator_norm R c n).
Local Notation gz := (@euclidean_operator_norm_is_norm R c n).
Local Notation op := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c n)).
Local Notation opp := (continuous_operator_norm_laws (@euclidean_hom_operator_space R c c)).
Local Notation adj := (@euclidean_rectangular_adjoint R c n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id Z)).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation Nor S y := (inner_normal_cone N B S y).
Local Notation BT := (@euclidean_inner_product R m).
Local Notation VV := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation top := (continuous_operator_norm_laws (@euclidean_hom_operator_space R n n)).
Local Notation fulladj := (@euclidean_adjoint R n).
Local Notation ident := (hom_of_linear (linear_id V)).
Local Notation Tan S y := (norm_tangent_cone N S y).
Variable S : set V.


(** Source for [aer_inward_cartan_range]: blueprint lt:new-chart-frame.
    Transport a fixed normal space by the orthogonal Cartan
    frame. Orthogonality to both signs of every tangent vector
    characterises the normal cone. *)
Lemma aer_inward_cartan_range (g : VV) (t : Hom T V) (a : ZV) (p : Hom V Z) (x : V) :
  euclidean_orthogonal_endomorphism g -> is_euclidean_frame_complement t a p ->
  (forall v, Tan S x v <-> exists w, g (t w) = v) ->
  range (hom_comp g a) = Nor S x /\
  forall v w, B (g (a v)) (g (a w)) = BZ v w.
Proof.
move=> [left right] comp tan.
change (hom_comp (fulladj g) g = ident) in left.
change (hom_comp g (fulladj g) = ident) in right.
have iso v w : B (g v) (g w) = B v w
  by rewrite -euclidean_adjoint_pairing -hom_compE left hom_of_linearE.
split; last by move=> v w; rewrite iso; exact (frame_complement_orthogonal comp v w).
apply/seteqP; split.
- move=> _ [v _ <-] y /tan [w <-].
  rewrite hom_compE iso (inner_symmetric hB) -euclidean_rectangular_adjoint_pairing
    (frame_complement_normal comp) (bil0r (inner_bilinear hA)).
  exact (lexx _).
move=> y norm.
pose v := fulladj g y.
have eqn : g v = y by rewrite /v -hom_compE right hom_of_linearE.
have neg w : B (t w) v <= 0.
  have test := norm _ ((tan _).2 (ex_intro _ w erefl)).
  by rewrite -eqn iso (inner_symmetric hB) in test.
have null : euclidean_rectangular_adjoint t v = 0.
  apply: (inner_vectors_ext hA)=> w.
  rewrite euclidean_rectangular_adjoint_pairing (bil0r (inner_bilinear hA)).
  have plus := neg w; have minus := neg (-w).
  rewrite -[(-w)]scaleN1r (linZ (hom_linear _)) (bilZl (inner_bilinear hB)) scaleN1r in minus.
  lra.
by exists (p v)=> //; rewrite hom_compE (frame_complement_range comp null).
Qed.

(** Source for [aer_inward_cartan_class]: blueprint eq:st:frame-class.
    Composition with the fixed inclusion is bounded and linear. *)
Lemma aer_inward_cartan_class (U : set V) (g : V -> VV) (a : ZV) :
  norm_class GN GO U g j -> norm_class GN gz U (fun x => hom_comp (g x) a) j.
Proof.
move=> reg.
pose P := @HomMap R VV ZV (fun h => hom_comp h a)
  (introT (asboolP _) (hom_precompose_linear a)).
have high : norm_bounded_linear ON oz P.
  exists (oz a); split; first exact (norm_operator_nonnegative (op _)).
  move=> h; rewrite mulrC.
  have hn := norm_operator_nonnegative (top h).
  apply: (norm_operator_least (op _) (mulr_ge0 hn (norm_operator_nonnegative (op _))))=> v.
  change (N (h (a v)) <= ON h * oz a * NZ v).
  rewrite -mulrA.
  exact (le_trans (norm_operator_bound (top h) _) (ler_wpM2l hn (norm_operator_bound (op a) v))).
exact (@norm_class_postcompose_linear R V VV ZV N ON oz GN GO gz U g P j high reg).
Qed.

(** Source for [aer_inward_cartan]: blueprint lt:new-chart-frame
    and Federer (1969), 5.4.12, p. 634. Use the Cartan frame of
    the straightening chart. The orthonormalisation is by
    Gram--Schmidt in the ambient space. *)
Theorem aer_inward_cartan x :
  @is_euclidean_submanifold R n m j.+1 S -> S x ->
  exists (U : set V) (F : V -> ZV),
    [ /\ U x, norm_class GN gz U F j,
      (forall y, U y -> S y -> range (F y) = Nor S y) &
      forall y, U y -> forall v w, B (F y v) (F y w) = BZ v w ].
Proof.
move=> surface sx.
have [U [W [s [r [Z0 st]]]]] := surface x sx.
have [p [g [_ [_ [proj [_ [reg [orth tan]]]]]]]] := submanifold_cartan_chart_frame st.
have [mn _] := submanifold_cartan_reference_basis Z0.
have [b [iso span]] := @grassmann_orthogonal_frame R T V BT B hA hB m
  (@coordinate_basis R m) (@coordinate_basisP R m) Z0.
pose t := hom_of_linear b.
have [a [q comp]] := @euclidean_frame_complement_exists R m n t mn iso.
have domain := norm_domain_interior_member GN (submanifold_straightening_neighbourhood st).
exists U,(fun y => hom_comp (g y) a); split=> //.
- exact (aer_inward_cartan_class a reg).
- move=> y uy sy.
  have image v : Tan S y v <-> exists w, g y (t w) = v.
    rewrite (tan y uy sy v); split.
    + move=> [z [fixz <-]].
      have [w eqn] := (span _).1 ((proj _).1 fixz).
      by exists w; rewrite /t hom_of_linearE eqn.
    move=> [w <-]; exists (t w); split=> //.
    apply/(proj _)/(span _); by exists w.
  exact (aer_inward_cartan_range (orth y uy) comp image).1.
move=> y uy v w.
have [left _] := orth y uy.
change (hom_comp (fulladj (g y)) (g y) = ident) in left.
rewrite !hom_compE -euclidean_adjoint_pairing -hom_compE left hom_of_linearE.
exact (frame_complement_orthogonal comp v w).
Qed.
End InwardCartan.
