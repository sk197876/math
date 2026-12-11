(** Allard (1972), 2.5(1), p. 423. The two local second
    fundamental forms of a class-two submanifold agree on
    both tangent arguments. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear ModuleQuotient GrassmannAbbreviations GrassmannSubspaces EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm HilbertFormCompactness EuclideanHomOperator
  FiniteCoordinates HomSpaceTopology EuclideanAdjoint EuclideanAdjointBound AdjointLaws
  RealNormUP NormDifferentialUP NormDifferentialFiniteCalculus NormDifferentialInverseIdentities
  NormRegularity NormClassOneUP NormDiffeomorphismUP EuclideanSubmanifoldUP SubmanifoldStraighteningTangent
  SubmanifoldStraighteningNormal TangentConeUP NormalConeUP.
From Allard Require Import FiniteSubmanifoldDerivative AllardFiniteSecondFundamentalForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteSecondFundamentalFormUnique.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation adj := (@euclidean_adjoint R n).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation Nor M a := (inner_normal_cone N P M a).

(** Source for [allard_2_5_1_finite_normal_field_value]: Allard
    2.5(1), p. 423, extension of a normal vector at one point to a
    normal test field. For a finite-class chart the inverse
    derivative transports the vector to a fixed normal covector.
    The adjoints of the straightening derivatives pull it back. *)
Lemma allard_2_5_1_finite_normal_field_value (M : set X) (a d : X) :
  @is_euclidean_submanifold R n m 2 M -> M a -> Nor M a d ->
  exists (U : set X) (G : X -> X) (L : Hom X X),
    G a=d /\ has_norm_differential N N U G a L /\
    forall x v, M x -> U x -> Tan M x v -> P v (G x)=0.
Proof.
move=> hM ha hd.
have [U [V [s [t [Z hChart]]]]] := hM a ha.
have hDf := submanifold_straightening_diffeomorphism hChart.
have haU := norm_domain_interior_member hN (submanifold_straightening_neighbourhood hChart).
have [D [hClass hD]] := @finite_euclidean_raw_differential R n n 1%N U s
  (norm_diffeomorphism_forward_class hDf).
have [E [_ hE]] := @finite_euclidean_raw_differential R n n 1%N V t
  (norm_diffeomorphism_inverse_class hDf).
have hsV x (hx : U x) : V (s x) := @norm_diffeomorphism_maps R X X N N hN hN U V s t 2%N hDf x hx.
have hts x (hx : U x) : t (s x)=x := @norm_diffeomorphism_left_inverse R X X N N hN hN U V s t 2%N hDf x hx.
have hLeft : cancel (D a) (E (s a)).
  have he := @norm_differentials_left_inverse R X X N N hN hN U V s t a (D a) (E (s a))
    hsV hts (hD a haU) (hE (s a) (hsV a haU)).
  move=> x; exact (congr1 (fun F : H => F x) he).
pose e := adj (E (s a)) d.
have heZ p : grassmann_val Z p -> P e p=0 :=
  (@submanifold_straightening_normal R n m 2 M U V a s t Z D E isT hChart hD hE a haU ha d).1 hd p.
have hLinear : linear (fun A : H => adj A e).
  move=> c A B; by rewrite euclidean_adjoint_linear hom_addE hom_scaleE.
pose J := @HomMap R H X (fun A => adj A e) (introT (asboolP _) hLinear).
have hJ : norm_bounded_linear ON N J.
  exists (N e); split; first exact: inner_norm_nonnegative.
  move=> A; rewrite mulrC.
  exact (@euclidean_adjoint_same_bound R n A (ON A)
    (hom_operator_norm_nonnegative hP hP (@coordinate_basisP R n) A)
    (hom_operator_norm_bound hP hP (@coordinate_basisP R n) A) e).
have [K hK] := (@norm_class_firstP R X H N ON hN hON U D).1 hClass.
have hDK := norm_class_one_differential hK haU.
exists U, (fun x => J (D x)), (hom_comp J (K a)); split.
- apply: (inner_vectors_ext hP)=> p.
  change (P p (adj (D a) e) = P p d).
  by rewrite /e !euclidean_adjoint_pairing hLeft.
- split; first exact: (@norm_differential_postcompose R X H X N ON N hN U D a (K a) J hDK hJ).
  move=> x p hx hxU hp.
  have hZ := (@submanifold_straightening_tangent R n m 2 M U V a s t Z D
    isT hChart hD x hxU hx p).1 hp.
  change (P p (adj (D x) e)=0).
  by rewrite euclidean_adjoint_pairing (inner_symmetric hP (D x p) e) (heZ _ hZ).
Qed.

(** Source for [allard_2_5_1_finite_second_fundamental_form_unique]:
    Allard 2.5(1), p. 423. The difference of the two values is
    normal. Extend this difference to a differentiable normal
    field, test both differential identities, and use positivity
    of the Euclidean scalar product on the difference. *)
Theorem allard_2_5_1_finite_second_fundamental_form_unique (M : set X) (a : X)
    (b b' : X -> X -> X) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  @is_local_second_fundamental_form R n M a b ->
  @is_local_second_fundamental_form R n M a b' ->
  forall u w, Tan M a u -> Tan M a w -> b u w=b' u w.
Proof.
move=> hM ha [_ _ hBN hB] [_ _ hBN' hB'] u w hu hw.
pose d := b u w-b' u w.
have hd : Nor M a d.
  move=> x hx; rewrite (inner_symmetric hP d x) /d (bilBr (inner_bilinear hP)).
  by rewrite (hBN u w x hu hw hx) (hBN' u w x hu hw hx) subrr.
have [U [G [L [hG [hD hField]]]]] := @allard_2_5_1_finite_normal_field_value M a d hM ha hd.
have h1 := hB U G L u w hField hD hu hw.
have h2 := hB' U G L u w hField hD hu hw.
rewrite hG in h1 h2.
have hEq : P (b u w) d = P (b' u w) d.
  apply: oppr_inj; by rewrite -h1 -h2.
have hDD : P d d=0 by rewrite {1}/d (bilBl (inner_bilinear hP)) hEq subrr.
by apply/eqP; rewrite -subr_eq0 -(inner_self_eq0 hP) hDD eqxx.
Qed.
End FiniteSecondFundamentalFormUnique.
