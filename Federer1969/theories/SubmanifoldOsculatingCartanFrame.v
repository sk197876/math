(** Federer (1969), 5.4.12, pp. 634--635. Osculating local Cartan
    frames from the exponential correction of 5.4.11. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Bilinear Hom AlgebraUP ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  EuclideanEndomorphismAlgebra EuclideanAdjoint EuclideanHomOperator OsculatingOrthogonalFrame
  OsculatingFrameBlockCorrection NormDifferentialUP NormClassOneUP NormRegularity
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP.
From Federer Require Import SubmanifoldCartanOrthogonalFrames.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OsculatingCartanFrame.
Variables (R : realType) (n m k : nat).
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

(** Source for [cartan_orthogonal_frame_inverse_pairing]: 5.4.12,
    p. 634, the orthonormality of the Cartan frame. Supporting
    inverse and inner product identities for its endomorphism. *)
Lemma cartan_orthogonal_frame_inverse_pairing (F : A) :
  euclidean_orthogonal_endomorphism F ->
  cancel F (ad F) /\ cancel (ad F) F /\
  forall u v : X, P (F u) (F v) = P u v.
Proof.
move=> [hL hR].
have hLeft : cancel F (ad F).
  move=> z; have he := congr1 (fun T : A=>T z) hL.
  change (hom_comp (ad F) F z = hom_of_linear (linear_id X) z) in he.
  by rewrite hom_compE hom_of_linearE in he.
have hRight : cancel (ad F) F.
  move=> z; have he := congr1 (fun T : A=>T z) hR.
  change (hom_comp F (ad F) z = hom_of_linear (linear_id X) z) in he.
  by rewrite hom_compE hom_of_linearE in he.
split=> //; split=> // u v.
rewrite -euclidean_adjoint_pairing.
change (P u (ad F (F v)) = P u v).
by rewrite hLeft.
Qed.

(** Source for [cartan_frame_normal_complement]: 5.4.12,
    p. 634, the last frame vectors span the normal plane. Supporting
    transfer of the perpendicular complement by an orthogonal map. *)
Lemma cartan_frame_normal_complement (B : set X) (x : X) (Z : G X m)
    (p F : A) :
  (forall z, p z=z <-> grassmann_val Z z) ->
  (forall z, (one-p) z=z <-> forall w, grassmann_val Z w -> P z w=0) ->
  euclidean_orthogonal_endomorphism F ->
  (forall y, norm_tangent_cone N B x y <-> exists z, p z=z /\ F z=y) ->
  forall y, inner_normal_cone N P B x y <-> exists z, (one-p) z=z /\ F z=y.
Proof.
move=> hpZ hqZ hF hTan y.
have [hLeft [hRight hPair]] := cartan_orthogonal_frame_inverse_pairing hF.
split.
- move=> hy; exists (ad F y); split; last exact: hRight.
  apply/(hqZ _)=> z hz.
  have hFz : norm_tangent_cone N B x (F z).
    apply/(hTan _); exists z; split=> //; exact: (hpZ z).2.
  have hFm : norm_tangent_cone N B x (F (-z)).
    apply/(hTan _); exists (-z); split=> //; apply/(hpZ _); exact: subspace_opp.
  have hplus := hy _ hFz.
  have hminus := hy _ hFm.
  have hFneg : F (-z) = -F z.
    exact (linearN (hom_as_linear F) z).
  have eNeg : P y (F (-z)) = -P y (F z).
    by rewrite hFneg -[(-F z)]scaleN1r (bilZr (inner_bilinear hP)) scaleN1r.
  rewrite eNeg in hminus.
  have hzero : P y (F z)=0 by lra.
  by rewrite -(hPair (ad F y) z) hRight.
move=> [z [hz <-]] w hw.
have [u [hu <-]] := (hTan w).1 hw.
by rewrite hPair ((hqZ z).1 hz u ((hpZ u).1 hu)).
Qed.

(** Source for [federer_5_4_12_local_osculating_cartan_frame]:
    5.4.12, pp. 634--635, the local Cartan frame osculating at a.
    The tangent and normal fields are the images of two fixed
    perpendicular blocks. Their derivatives at a take values in
    the opposite blocks, as in the two displayed derivative rules.
    A class-(k+2) submanifold has a local class-(k+1) frame. *)
Theorem federer_5_4_12_local_osculating_cartan_frame (B : set X) (a : X) :
  @is_euclidean_submanifold R n m k.+2 B -> B a ->
  exists (U : set X) (Z : G X m) (p : A) (f : X -> A) (M : Hom X A),
    norm_domain_interior N U a /\
    ad p=p /\ mul p p=p /\
    (forall z, p z=z <-> grassmann_val Z z) /\
    (forall z, (one-p) z=z <-> forall w, grassmann_val Z w -> P z w=0) /\
    norm_class hN hON U f k.+1 /\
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
have hUa := submanifold_straightening_neighbourhood hChart.
have haU := norm_domain_interior_member hN hUa.
have [p [g [hPa [hPP [hpZ [hqZ [hgc [hgO hgTan]]]]]]]] := submanifold_cartan_chart_frame hChart.
have hk : (1 <= k.+1)%N by [].
have hg1 := (norm_class_firstP hN hON U g).1 (norm_class_lower hk hgc).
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
split; first exact: hfC hgc.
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
