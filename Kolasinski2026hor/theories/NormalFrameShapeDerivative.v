(** MK2, Lemma 3.2(1), the derivative of an osculating normal field
    and the sign of the shape endomorphism. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerProductLaws InnerNorm
  HilbertFormCompactness EuclideanHomOperator FiniteCoordinates HomSpaceTopology
  NormDifferentialUP NormDifferentialFiniteCalculus EuclideanSubmanifoldUP SubmanifoldTangentPlane
  TangentConeUP NormalConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalFrameShapeDerivative.
Variables (R : realType) (n m r : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R r).
Local Notation H := (Hom Z X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation NC := (inner_norm (@euclidean_inner_productP R r)).
Local Notation ON := (@euclidean_operator_norm R r n).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation Nor M a := (inner_normal_cone N P M a).

(** Source for [mk2_submanifold_normal_pairing]: MK2 3.2(1),
    the pairing of the derivative of a normal field uses the linear
    normal space of Federer 3.1.21. Supporting fact converting the
    cone definition to perpendicularity on a submanifold. *)
Lemma mk2_submanifold_normal_pairing (M : set X) (x v : X) :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  Nor M x v <-> forall t, Tan M x t -> P t v = 0.
Proof.
move=> hM hx.
have [T hT] := @submanifold_tangent_plane R n m 2 M x isT hM hx.
split.
- move=> hNor t ht.
  have htN : Tan M x (-t).
    rewrite hT; apply: subspace_opp; by move: ht; rewrite hT.
  have h1 := hNor t ht.
  have h2 := hNor (-t) htN.
  have he : P v (-t) = -P v t.
    by rewrite -[(-t)]scaleN1r (bilZr (inner_bilinear hP)) scaleN1r.
  rewrite he in h2.
  rewrite (inner_symmetric hP); lra.
move=> h t ht.
by rewrite (inner_symmetric hP) (h t ht).
Qed.

(** Source for [mk2_osculating_normal_shape_derivative]: MK2 3.2(1),
    the two displays following the formula for D phi(a,b). For fixed
    coefficients z, the normal field F(x)z has tangent derivative at a.
    The Allard identity identifies this derivative with -Q_a(v)t,
    where v = F(a)z. This packages the finite sum of the derivative
    identities for the individual normal frame vectors. *)
Lemma mk2_osculating_normal_shape_derivative (M U : set X) (a : X)
    (F : X -> H) (D : Hom X H) (z : Z) (b : X -> X -> X) (Q : Hom X X) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  @is_local_second_fundamental_form R n M a b ->
  (forall x,U x -> M x -> Nor M x (F x z)) ->
  has_norm_differential N ON U F a D ->
  (forall t,Tan M a t -> Tan M a (D t z) /\ Tan M a (Q t)) ->
  (forall t u,Tan M a t -> Tan M a u -> P (Q t) u = P (b t u) (F a z)) ->
  forall t,Tan M a t -> D t z = -Q t.
Proof.
move=> hM ha [hSym _ _ hLaw] hNor hD hTT hQ t ht.
pose J : Hom H X := @HomMap R H X (fun T=>T z) (introT (asboolP _) (@hom_eval_linear R Z X z)).
have hJ : norm_bounded_linear ON N J.
  exists (NC z); split; first exact: inner_norm_nonnegative.
  move=> T; rewrite mulrC.
  exact (hom_operator_norm_bound (@euclidean_inner_productP R r) hP (@coordinate_basisP R r) T z).
have hDiff := @norm_differential_postcompose R X H X N ON N hN U F a D J hD hJ.
have hField x u (hxM : M x) (hxU : U x) (hu : Tan M x u) : P u (F x z) = 0.
  exact ((@mk2_submanifold_normal_pairing M x (F x z) hM hxM).1
    (hNor x hxU hxM) u hu).
have hPair u (hu : Tan M a u) : P u (D t z) = -P u (Q t).
  have he := hLaw U (fun x=>F x z) (hom_comp J D) u t hField hDiff hu ht.
  change (P u (D t z) = -P (b u t) (F a z)) in he.
  by rewrite (inner_symmetric hP u (Q t)) (hQ t u ht hu) -(hSym u t hu ht).
have [T hT] := @submanifold_tangent_plane R n m 2 M a isT hM ha.
pose y := D t z + Q t.
have hY : Tan M a y.
  have [h1 h2] := hTT t ht.
  rewrite hT in h1 h2 *; exact: subspace_add h1 h2.
have hy : y = 0.
  apply/eqP; rewrite -(inner_self_eq0 hP); apply/eqP.
  rewrite {2}/y (bilDr (inner_bilinear hP)) (hPair y hY).
  exact: addNr.
apply/eqP; rewrite -subr_eq0 opprK.
by change (y == 0); rewrite hy.
Qed.
End NormalFrameShapeDerivative.
