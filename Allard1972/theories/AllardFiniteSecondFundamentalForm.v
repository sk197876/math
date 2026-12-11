(** Allard (1972), 2.5(1), p. 423. The local second fundamental
    form for a submanifold of class two, as used in MK2 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations GrassmannHomogeneousSpace EuclideanInnerProduct InnerProductUP
  InnerNorm InnerNormInequalities HilbertFormCompactness FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomSpaceTopology
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity NormDifferentialChain
  NormDifferentialLocal NormDifferentialInverseIdentities NormDifferentialBilinearProduct
  NormDiffeomorphismUP EuclideanSubmanifoldUP SubmanifoldStraighteningMembership
  SubmanifoldStraighteningTangent SubmanifoldTangentPlane TangentConeUP TangentClosedSubspace
  FiniteNormSubspaceClosed NormVanishingTangent.
From Allard Require Import AllardSecondFundamentalForm.
From Allard Require Import FiniteSubmanifoldDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteSecondFundamentalForm.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation Tan B a := (norm_tangent_cone N B a).

(** Source for [is_local_second_fundamental_form]: Allard 2.5(1),
    p. 423, the symmetric bilinear map into the normal plane and its
    pairing with the derivative of a normal field. For the class-two
    case each test field is given locally by a differentiable extension. *)
Definition is_local_second_fundamental_form (M : set X) (a : X) (b : X -> X -> X) : Prop :=
  [/\ forall v w, Tan M a v -> Tan M a w -> b v w = b w v,
    forall c v v' w, Tan M a v -> Tan M a v' -> Tan M a w ->
      b (c *: v + v') w = c *: b v w + b v' w,
    forall v w u, Tan M a v -> Tan M a w -> Tan M a u -> P u (b v w)=0 &
    forall (W : set X) G L v w,
      (forall x u,M x -> W x -> Tan M x u -> P u (G x)=0) ->
      has_norm_differential N N W G a L -> Tan M a v -> Tan M a w ->
      P v (L w) = -P (b v w) (G a)].

(** Source for [allard_2_5_1_local_second_fundamental_form]:
    Allard 2.5(1), p. 423, the existence proof for b(M,a).
    Differentiate the pairing of the chart tangent field with G and
    project the second differential of the inverse chart to the normal
    plane. In the straightening chart the pairing vanishes on the
    coordinate plane, so its relative derivative vanishes there. *)
Theorem allard_2_5_1_local_second_fundamental_form (M : set X) (a : X) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  exists b, is_local_second_fundamental_form M a b.
Proof.
move=> hM ha.
have [U [V [s [t [Z hC]]]]] := hM a ha.
have hDf := submanifold_straightening_diffeomorphism hC.
have hUa := norm_domain_interior_member hN (submanifold_straightening_neighbourhood hC).
have [D [_ hD]] := @finite_euclidean_raw_differential R n n 1%N U s
  (norm_diffeomorphism_forward_class hDf).
have [E [hEc hE]] := @finite_euclidean_raw_differential R n n 1%N V t
  (norm_diffeomorphism_inverse_class hDf).
have hsV x (hx : U x) : V (s x) := @norm_diffeomorphism_maps R X X N N hN hN U V s t 2%N hDf x hx.
have htU y (hy : V y) : U (t y) := @norm_diffeomorphism_inverse_maps R X X N N hN hN U V s t 2%N hDf y hy.
have hts x (hx : U x) : t (s x)=x := @norm_diffeomorphism_left_inverse R X X N N hN hN U V s t 2%N hDf x hx.
have hst y (hy : V y) : s (t y)=y := @norm_diffeomorphism_right_inverse R X X N N hN hN U V s t 2%N hDf y hy.
have hT x (hx : U x) (hMx : M x) v :
    Tan M x v <-> grassmann_val Z (D x v).
  exact (@submanifold_straightening_tangent R n m 2 M U V a s t Z D isT hC hD x hx hMx v).
have hLeft x (hx : U x) : cancel (D x) (E (s x)).
  have he := @norm_differentials_left_inverse R X X N N hN hN U V s t x (D x) (E (s x))
    hsV hts (hD x hx) (hE (s x) (hsV x hx)).
  move=> v; exact (congr1 (fun F : H=>F v) he).
have hRight y (hy : V y) : cancel (E y) (D (t y)).
  have he : has_norm_differential N N U s (t y) (D (t y)) := hD _ (htU y hy).
  have h := @norm_differentials_left_inverse R X X N N hN hN V U t s y (E y) (D (t y))
    htU hst (hE y hy) he.
  move=> z; exact (congr1 (fun F : H=>F z) h).
pose a0 := s a.
have ha0 : V a0 := hsV a hUa.
have ht0 : t a0=a := hts a hUa.
have hZa0 : grassmann_val Z a0 := (submanifold_straightening_membership hC hUa).1 ha.
have [DE hDE] := (norm_class_firstP hN hON V E).1 hEc.
have hD0 := norm_class_one_differential hDE ha0.
have [T hTn] := @submanifold_tangent_plane R n m 2 M a isT hM ha.
pose p := @grassmann_projection R (R_n R m) X (@euclidean_inner_product R m) P
  (@euclidean_inner_productP R m) hP m (@coordinate_basis R m) (@coordinate_basisP R m) T.
have [hp hr] := @grassmann_projectionP R (R_n R m) X (@euclidean_inner_product R m) P
  (@euclidean_inner_productP R m) hP m (@coordinate_basis R m) (@coordinate_basisP R m) T.
pose b0 v w := DE a0 (D a w) (D a v).
pose b v w := b0 v w - p (b0 v w).
have hSym v w : b0 v w=b0 w v := derivative_field_symmetric hE hD0 _ _.
exists b; split.
- by move=> v w _ _; rewrite /b hSym.
- move=> c v v' w _ _ _; rewrite /b /b0 (hom_linear (D a) c v v').
  rewrite (hom_linear (DE a0 (D a w)) c) (hom_linear p c).
  by rewrite scalerBr opprD addrACA.
- move=> v w u _ _ hu.
  rewrite (inner_symmetric hP); apply: hr.
  by move: hu; rewrite hTn.
move=> W G L v w hG hDG hv hw.
have hWa := norm_domain_interior_member hN (norm_differential_interior hDG).
pose v' := D a v.
pose w' := D a w.
have hv' : grassmann_val Z v' := (hT a hUa ha v).1 hv.
have hw' : grassmann_val Z w' := (hT a hUa ha w).1 hw.
rewrite -ht0 in hDG.
have hcomp := norm_differential_chain hN hN hN (hE _ ha0) hDG.
have hD0' := norm_differential_restrict (fun y (hy : V y /\ W (t y))=>hy.1)
  (norm_differential_interior hcomp) hD0.
pose pair (K : H) (y : X) : R^o := P (K v') y.
have hPair : bilinear pair.
  split.
  - move=> y c K K'; rewrite /pair.
    have -> : (c *: K + K') v' = c *: K v' + K' v' by exact: hom_addE.
    exact ((euclidean_inner_bilinear R n).1 y c (K v') (K' v')).
  move=> K c y y'; exact ((euclidean_inner_bilinear R n).2 (K v') c y y').
have hBound K y : `|pair K y| <= N v' * (ON K * N y).
  apply: le_trans (inner_cauchy hP (K v') y) _.
  rewrite mulrA [N v' * _]mulrC.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  exact (hom_operator_norm_bound hP hP (@coordinate_basisP R n) K v').
have hF := @norm_differential_bilinear_product R X H X R^o N ON N
  (fun t : R^o => `|t|) hN hON hN (scalar_absolute_value_norm R) pair hPair (N v')
  (fun y=>V y /\ W (t y)) E (fun y=>G (t y)) a0 (DE a0) (hom_comp L (E a0))
  (inner_norm_nonnegative _ _) hBound hD0' hcomp.
have hzero y (hy : grassmann_val Z y) (hDom : V y /\ W (t y)) : pair (E y) (G (t y))=0.
  have hxU := htU y hDom.1.
  have hxM : M (t y).
    apply: (submanifold_straightening_membership hC hxU).2.
    by rewrite (hst y hDom.1).
  have hu : Tan M (t y) (E y v').
    apply: (hT (t y) hxU hxM _).2.
    by rewrite (hRight y hDom.1).
  exact (hG (t y) (E y v') hxM hDom.2 hu).
have hClosed := @finite_norm_subspace_closed R X N hN n (@coordinate_basis R n)
  (@coordinate_basisP R n) (grassmann_val Z) m (grassmann_proof Z).
have hCl : @closure (real_norm_metric_space hN) (grassmann_val Z) a0 := subset_closure hZa0.
have hwT : norm_tangent_cone N (grassmann_val Z) a0 w'.
  by rewrite (@norm_tangent_closed_subspace R X N hN (grassmann_val Z) a0 hClosed hZa0).
have he := (@norm_differential_vanishing_tangent R X R^o N (fun t:R^o=>`|t|)
  hN (scalar_absolute_value_norm R) _ _ _ a0 _ hF hCl hzero).2 w' hwT.
change (pair (DE a0 w') (G (t a0)) + pair (E a0) (L (E a0 w'))=0) in he.
rewrite /pair /v' /w' ht0 (hLeft a hUa v) (hLeft a hUa w) in he.
have hpT : Tan M a (p (b0 v w)) by rewrite hTn; exact: hp.
have hp0 := hG a (p (b0 v w)) ha hWa hpT.
have hb : P (b v w) (G a) = P (b0 v w) (G a).
  by rewrite /b (bilBl (inner_bilinear hP)) hp0 subr0.
rewrite hb.
move: he; rewrite addrC=> /eqP; rewrite addr_eq0=> /eqP ->.
by [].
Qed.
End FiniteSecondFundamentalForm.
