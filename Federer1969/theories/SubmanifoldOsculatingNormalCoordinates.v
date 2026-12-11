(** Federer (1969), 5.4.12, pp. 634–635. The normal part of the local
    osculating Cartan frame viewed as a family of orthogonal injections. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom AlgebraUP ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm
  HilbertFormCompactness EuclideanEndomorphismAlgebra EuclideanHomOperator
  HomSpaceTopology FiniteCoordinates OrthogonalMaps OsculatingOrthogonalFrame
  NormDifferentialUP NormDifferentialFiniteCalculus NormRegularity
  NormRegularityLinearMaps EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Federer Require Import SubmanifoldOsculatingCartanFrame.
From Federer Require Import SubmanifoldCartanNormalCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OsculatingNormalCoordinates.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n - m)).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation L := (Hom Y X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_product R (n - m)).
Local Notation hQ := (@euclidean_inner_productP R (n - m)).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation FN := (@euclidean_operator_norm R (n - m) n).
Local Notation hFN := (@euclidean_operator_norm_is_norm R (n - m) n).
Local Notation one := (alg_one A).

(** Source for [federer_5_4_12_local_osculating_normal_coordinates]:
    Federer 5.4.12, pp. 634–635, the orthonormal normal fields and
    their tangent derivatives at the base point. Pack the normal
    fields into one linear isometry on R^(n-m), as in the definition
    of R_x in MK2 3.2(1). Restriction to the fixed normal block
    preserves the regularity of the ambient Cartan frame. *)
Theorem federer_5_4_12_local_osculating_normal_coordinates
    (B : set X) (a : X) :
  @is_euclidean_submanifold R n m k.+2 B -> B a ->
  (m <= n)%N /\ exists (U : set X) (F : X -> L) (D : Hom X L),
    norm_domain_interior N U a /\
    norm_class hN hFN U F k.+1 /\
    has_norm_differential N FN U F a D /\
    (forall x,U x -> is_orthogonal_map Q P (hom_as_linear (F x))) /\
    (forall x,U x -> B x -> forall v,
      inner_normal_cone N P B x v <-> exists y, F x y = v) /\
    forall t y, norm_tangent_cone N B a (D t y).
Proof.
move=> hB ha.
have [U [Z [p [f [M [hUa [_ [_ [_ [hqZ [hf [hfO [hSub [hD hOsc]]]]]]]]]]]]]] :=
  @federer_5_4_12_local_osculating_cartan_frame R n m k B a hB ha.
have [hmn [E [hE hImg]]] := submanifold_cartan_reference_normal_coordinates Z.
pose J : Hom A L := @HomMap R A L (fun G => hom_comp G E)
  (introT (asboolP _) (hom_precompose_linear E)).
have hJE (G : A) y : J G y = G (E y).
  change (hom_comp G E y = G (E y)); exact: hom_compE.
have hE_norm y : N (E y) = inner_norm hQ y.
  exact: (orthogonal_map_norm hQ hP hE y).
have hJ : norm_bounded_linear ON FN J.
  exists 1; split; first exact: ler01.
  move=> G; rewrite mul1r; apply: hom_operator_norm_least.
    exact: hom_operator_norm_nonnegative.
  move=> y; rewrite hJE -hE_norm; exact: hom_operator_norm_bound.
have hQE y : (one - p) (E y) = E y.
  apply/(hqZ _)/(hImg _); by exists y.
split=> //; exists U, (fun x => J (f x)), (hom_comp J M).
split=> //; split.
  exact: (norm_class_postcompose_linear hFN hJ hf).
split.
  exact: (norm_differential_postcompose hN hD hJ).
split.
  move=> x hx y z; rewrite !hom_as_linearE !hJE.
  have [_ [_ hPair]] := cartan_orthogonal_frame_inverse_pairing (hfO x hx).
  by rewrite hPair; exact: hE y z.
split.
  move=> x hx hb v; rewrite (hSub x hx hb v).2; split.
    move=> [w [hw hfw]].
    have [y hy] := (hImg w).1 ((hqZ w).1 hw).
    by exists y; rewrite hJE hy.
  move=> [y hy]; exists (E y); split; first exact: hQE.
  by rewrite -hJE.
move=> t y.
have he : hom_comp J M t y = M t (E y).
  rewrite (hom_compE J M t); exact: hJE.
rewrite he; exact: (hOsc t (E y)).2 (hQE y).
Qed.
End OsculatingNormalCoordinates.
