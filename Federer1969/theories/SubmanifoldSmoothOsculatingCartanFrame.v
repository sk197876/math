(** Federer (1969), 5.4.12, pp. 634--635. A single smooth local
    osculating Cartan frame from the correction of 5.4.11. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import TensorUP Hom AlgebraUP ModuleQuotient
  GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  EuclideanEndomorphismAlgebra EuclideanHomOperator OsculatingOrthogonalFrame
  OsculatingFrameBlockCorrection NormDifferentialUP NormClassOneUP
  NormRegularity EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP
  TangentConeUP NormalConeUP.
From Federer Require Import SubmanifoldOsculatingCartanFrame.
From Federer Require Import SubmanifoldSmoothCartanFrame.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OsculatingCartanFrame.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation ad := (@euclidean_endomorphism_adjoint R n).
Local Notation one := (alg_one A).
Local Notation mul := (alg_mul A).
Local Notation K := (@endomorphism_sandwich R n).

(** Source for [federer_5_4_12_smooth_local_osculating_cartan_frame]:
    5.4.12, pp. 634--635, the local Cartan frame osculating at a.
    The tangent and normal fields are the images of two fixed
    perpendicular blocks. Their derivatives at a take values in
    the opposite blocks, as in the two displayed derivative rules.
    The chart and corrected frame are fixed for every finite class. *)
Theorem federer_5_4_12_smooth_local_osculating_cartan_frame
    (B : set X) (a : X) :
  @is_euclidean_smooth_submanifold R n m B -> B a ->
  exists (U : set X) (Z : G X m) (p : A) (f : X -> A) (M : Hom X A),
    norm_domain_interior N U a /\
    ad p=p /\ mul p p=p /\
    (forall z, p z=z <-> grassmann_val Z z) /\
    (forall z, (one-p) z=z <-> forall w, grassmann_val Z w -> P z w=0) /\
    norm_class_all_orders hN hON U f /\
    (forall x,U x -> euclidean_orthogonal_endomorphism (f x)) /\
    (forall x,U x -> B x -> forall y,
      (norm_tangent_cone N B x y <-> exists z, p z=z /\ f x z=y) /\
      (inner_normal_cone N P B x y <-> exists z, (one-p) z=z /\ f x z=y)) /\
    has_norm_differential N ON U f a M /\
    forall d z,
      (p z=z -> inner_normal_cone N P B a (M d z)) /\
      ((one-p) z=z -> norm_tangent_cone N B a (M d z)).
Proof.
move=> hB ha.
have [U [V [s [t [Z hChart]]]]] := hB a ha.
have hUa := submanifold_straightening_neighbourhood (hChart 0%N).
have haU := norm_domain_interior_member hN hUa.
have [p [g [hPa [hPP [hpZ [hqZ [hgc [hgO hgTan]]]]]]]] :=
  submanifold_smooth_cartan_chart_frame hChart.
have hg1 := (norm_class_firstP hN hON U g).1 (hgc 1%N).
have [D hD] := hg1.
have hDa := norm_class_one_differential hD haU.
have [E hE] := @federer_5_4_11 R n.
have [C [f [M [_ [_ [hfC [hFa [hfO [hPres [hDiff hBlocks]]]]]]]]]] :=
  @hE X N hN U g a (D a) p hPa hPP hgO hDa.
have hTan x (hx : U x) (hb : B x) y :
    norm_tangent_cone N B x y <-> exists z, p z=z /\ f x z=y.
  rewrite (hgTan x hx hb y).
  change ([set y' | exists z, p z=z /\ g x z=y'] y <->
    [set y' | exists z, p z=z /\ f x z=y'] y).
  by rewrite (hPres x hx).
have hSub x (hx : U x) (hb : B x) y :
    (norm_tangent_cone N B x y <-> exists z, p z=z /\ f x z=y) /\
    (inner_normal_cone N P B x y <-> exists z, (one-p) z=z /\ f x z=y).
  split; first exact (hTan x hx hb y).
  exact: (cartan_frame_normal_complement hpZ hqZ (hfO x hx) (hTan x hx hb) y).
exists U,Z,p,f,M; split=> //; split=> //; split=> //; split=> //; split=> //.
split; first by move=> k; exact: hfC (hgc k).
split=> //; split=> //; split=> //.
have [_ [hInv _]] := cartan_orthogonal_frame_inverse_pairing (hfO a haU).
have hQ z : (one-p) z = z-p z.
  change (hom_of_linear (linear_id X) z - p z = z-p z).
  by rewrite hom_of_linearE.
move=> d z.
have [_ [hPBlock hQBlock]] := hBlocks d.
set w := ad (f a) (M d z).
split.
- move=> hz; apply/(hSub a haU ha (M d z)).2.
  exists w; split; last exact (hInv _).
  have hzero := congr1 (fun T : A=>T z) hPBlock.
  change (p (ad (g a) (M d (p z)))=0) in hzero.
  rewrite hz -hFa -/w in hzero.
  by rewrite hQ hzero subr0.
move=> hz; apply/(hSub a haU ha (M d z)).1.
exists w; split; last exact (hInv _).
have hzero := congr1 (fun T : A=>T z) hQBlock.
change ((one-p) (ad (g a) (M d ((one-p) z)))=0) in hzero.
rewrite hz -hFa -/w hQ in hzero.
apply/eqP; by rewrite eq_sym -subr_eq0 hzero.
Qed.
End OsculatingCartanFrame.
