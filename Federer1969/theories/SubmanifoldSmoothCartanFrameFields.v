(** Federer (1969), 5.4.12, p. 634. The printed smooth osculating
    frame as an ordered family of tangent and normal fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom AlgebraUP ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm
  HilbertFormCompactness FiniteCoordinates FinitePrefixes FiniteSpanSpace
  OrthonormalFamilies EuclideanEndomorphismAlgebra EuclideanHomOperator
  HomSpaceTopology NormDifferentialUP NormDifferentialFiniteCalculus
  NormRegularity NormRegularityLinearMaps FiniteInnerSmoothSubmanifoldUP
  TangentConeUP NormalConeUP.
From Federer Require Import SubmanifoldCartanReferencePlane
  SubmanifoldOsculatingCartanFrame.
From Federer Require Import SubmanifoldSmoothOsculatingCartanFrame.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CartanFrameFields.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation one := (alg_one A).

(** Source for [federer_5_4_12_smooth_cartan_frame_fields]: 5.4.12, p. 634,
    the definition of a Cartan frame and the display defining an
    osculating frame. The first m fields are tangent and the last
    n-m are normal. The actual ambient differentials satisfy the
    same-block pairing equations in every direction. A single
    chosen family is smooth on the actual neighbourhood. *)
Theorem federer_5_4_12_smooth_cartan_frame_fields (B : set X) (a : X) :
  @is_euclidean_smooth_submanifold R n m B -> B a ->
  exists (U : set X) (F : 'I_n -> X -> X) (D : 'I_n -> Hom X X),
    (m <= n)%N /\
    norm_domain_interior N U a /\
    (forall i,norm_class_all_orders hN hN U (F i) /\
      has_norm_differential N N U (F i) a (D i)) /\
    (forall x,U x -> orthonormal_family P (fun i=>F i x)) /\
    (forall x,U x -> B x -> forall (i : 'I_n),
      ((i < m)%N -> norm_tangent_cone N B x (F i x)) /\
      ((m <= i)%N -> inner_normal_cone N P B x (F i x))) /\
    forall d (i j : 'I_n),
      (((i < m)%N /\ (j < m)%N) \/ ((m <= i)%N /\ (m <= j)%N)) ->
      P (D i d) (F j a)=0.
Proof.
move=> hB ha.
have [U [Z [p [f [M hFrame]]]]] :=
  federer_5_4_12_smooth_local_osculating_cartan_frame hB ha.
have [hUa [_ [_ [hpZ [hqZ [hf [hfO [hSub [hD hOsc]]]]]]]]] := hFrame.
have haU := norm_domain_interior_member hN hUa.
have [hmn [e [_ [he hSpan]]]] := submanifold_cartan_reference_basis Z.
pose q := one-p.
have hFirst (i : 'I_n) : (i < m)%N -> p (e i)=e i.
  move=> hi; apply/(hpZ _)/(hSpan _).
  have ei : i = widen_ord hmn (Ordinal hi) by apply: val_inj.
  rewrite ei.
  exact (@finite_span_generator R X m (family_prefix hmn e) (Ordinal hi)).
have hLast (i : 'I_n) : (m <= i)%N -> q (e i)=e i.
  move=> hi; apply/(hqZ _)=> z /(hSpan _) [c ->].
  rewrite (inner_symmetric hP (e i)) -(inner_coordinateE hP) linear_sum.
  apply: big1=> j _.
  rewrite linearZ inner_coordinateE /family_prefix he.
  have hji : widen_ord hmn j != i.
    apply/eqP=> hij.
    have heq : (j : nat) = i := congr1 val hij.
    have hlt : (j < m)%N := ltn_ord j.
    by rewrite heq ltnNge hi in hlt.
  change (c j * (if widen_ord hmn j == i then 1 else 0)=0).
  by rewrite (negbTE hji) mulr0.
pose Ev (z : X) : Hom A X := @HomMap R A X (fun T=>T z)
  (introT (asboolP _) (@hom_eval_linear R X X z)).
have hEv z : norm_bounded_linear ON N (Ev z).
  exists (N z); split; first exact: inner_norm_nonnegative.
  move=> T; rewrite mulrC.
  exact (hom_operator_norm_bound hP hP (@coordinate_basisP R n) T z).
pose F (i : 'I_n) (x : X) := f x (e i).
pose D (i : 'I_n) := hom_comp (Ev (e i)) M.
exists U,F,D; split=> //; split=> //; split.
- move=> i; split.
  + move=> k.
    exact (@norm_class_postcompose_linear R X A X N ON N hN hON hN
      U f (Ev (e i)) k (hEv _) (hf k)).
  exact (@norm_differential_postcompose R X A X N ON N hN
    U f a M (Ev (e i)) hD (hEv _)).
split.
- move=> x hx i j.
  have [_ [_ hPair]] := cartan_orthogonal_frame_inverse_pairing (hfO x hx).
  by rewrite /F hPair he.
split.
- move=> x hx hb i; split.
  + move=> hi; apply/(hSub x hx hb _).1.
    exists (e i); split=> //; exact: hFirst.
  move=> hi; apply/(hSub x hx hb _).2.
  exists (e i); split=> //; exact: hLast.
have [_ [_ hPair]] := cartan_orthogonal_frame_inverse_pairing (hfO a haU).
move=> d i j hb; rewrite /D hom_compE /F.
change (P (M d (e i)) (f a (e j))=0).
case: hb=> [[hi hj]|[hi hj]].
- have hN0 := (hOsc d (e i)).1 (hFirst i hi).
  have [v [hv <-]] := (hSub a haU ha (M d (e i))).2.1 hN0.
  rewrite hPair; exact ((hqZ v).1 hv (e j) ((hpZ _).1 (hFirst j hj))).
have hT0 := (hOsc d (e i)).2 (hLast i hi).
have [v [hv <-]] := (hSub a haU ha (M d (e i))).1.1 hT0.
rewrite hPair (inner_symmetric hP).
exact ((hqZ _).1 (hLast j hj) v ((hpZ v).1 hv)).
Qed.
End CartanFrameFields.
