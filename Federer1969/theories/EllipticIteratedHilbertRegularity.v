(** Federer (1969), 5.2.5, pp. 538–539, application of the
    Sobolev inequality to the actual qth differential. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp.
From Federer Require Import Hom LinearGroupTopology RealNormUP InnerProductUP InnerNorm
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormClassHigherUP
  NormClassHigherDerivative NormClassHigherPostcompose
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearGroupingFamily
  ContinuousMultilinearPostcompose NormHigherDifferentialUP
  NormHigherDifferentialUnique NormHigherDifferentialLocal
  NormHigherDifferentialGrouping NormHigherDifferentialPostcompose MultilinearArguments
  SobolevHilbertDifferential EllipticIteratedHilbertSquares.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_iterated_differential_hilbert_class]:
    Federer 5.2.5, p. 539, applies 5.2.4 to D^q f and uses
    (q+i)! |D^(q+i) f|^2 = i! q! |D^i D^q f|^2.
    The derivative is of the given class in the normalized Hilbert
    target on the original domain, and all evaluated differentials
    are their actual graphs from 3.1.11, pp. 218–221. *)
Theorem elliptic_iterated_differential_hilbert_class (R : realType)
    (X Y : lmodType R) (B : X -> X -> R) (C : Y -> Y -> R)
    (hB : is_inner_product B) (hC : is_inner_product C)
    (Z : nat -> lmodType R)
    (ev : forall j, {ffun 'I_j -> X} -> Hom (Z j) Y)
    (ZN : forall j, Z j -> R)
    (hZ : forall j, is_continuous_multilinear_space (inner_norm hB) (inner_norm hC)
      (@ev j) (@ZN j))
    m q i (e : 'I_m -> X)
    (H : Z q -> Z q -> R) (hH : is_inner_product H)
    (W P : nat -> lmodType R)
    (ew : forall j, {ffun 'I_j -> X} -> Hom (W j) (Z q))
    (WN : forall j, W j -> R)
    (ep : forall j, {ffun 'I_j -> X} -> Hom (P j) (Z q))
    (PN : forall j, P j -> R)
    (hW : forall j, is_continuous_multilinear_space (inner_norm hB) (@ZN q)
      (@ew j) (@WN j))
    (hP : forall j, is_continuous_multilinear_space (inner_norm hB) (inner_norm hH)
      (@ep j) (@PN j))
    (A : X -> Prop) (f : X -> Y) (G : X -> Z q) :
  (forall z, inner_norm hH z = sobolev_hilbert_differential_length hC e (@ev q) z) ->
  norm_bounded_linear (@ZN q) (inner_norm hH) (hom_identity (Z q)) ->
  norm_class_higher (inner_norm hB) (inner_norm hC) ev ZN A f (q+i)%N ->
  (forall x, A x -> has_norm_higher_differential (inner_norm hB) ev ZN A f q x (G x)) ->
  norm_class_higher (inner_norm hB) (inner_norm hH) ep PN A G i /\
  forall x, A x -> forall (z : Z (q+i)%N) (p : P i),
    has_norm_higher_differential (inner_norm hB) ev ZN A f (q+i)%N x z ->
    has_norm_higher_differential (inner_norm hB) ep PN A G i x p ->
    (q+i)`!%:R * (sobolev_hilbert_differential_length hC e (@ev (q+i)%N) z)^+2 =
      q`!%:R * (i`!%:R * (sobolev_hilbert_differential_length hH e (@ep i) p)^+2).
Proof.
move=> hNorm hBound hf hG.
pose NX := inner_norm hB.
pose NY := inner_norm hC.
pose NH := inner_norm hH.
have hNX := inner_norm_real_norm hB.
have hNY := inner_norm_real_norm hC.
have hNH := inner_norm_real_norm hH.
have hNQ := continuous_multilinear_norm_is_norm hNY (hZ q).
pose I := hom_identity (Z q).
have hId : (fun x => I (G x)) = G by apply: funext=>x; rewrite /I hom_identityE.
have hOp := @norm_class_higher_derivative_field R q i X Y NX NY
  hNX hNY Z ev ZN hZ W ew WN hW A f G hf hG.
have hClass := @norm_class_higher_postcompose R X (Z q) (Z q)
  NX (@ZN q) NH hNX hNQ hNH W P ew WN ep PN hW hP A G I i hBound hOp.
rewrite hId in hClass.
split; first exact hClass.
have [J [K [hJ [hJN [hJK hKJ]]]]] :=
  continuous_multilinear_grouping_family_exists hNX hNY hZ hW.
have [T [hT hTB]] := continuous_multilinear_postcompose_family_exists hW hP hBound.
have hGRep x z : has_norm_higher_differential NX ev ZN A f q x z -> G x = z.
  move=> hz.
  have hx := norm_higher_differential_domain hNX hz.
  exact: (norm_higher_differential_unique hNX hNY hZ (hG x hx) hz).
pose D x := exists z, has_norm_higher_differential NX ev ZN A f q x z.
have hAD x : A x -> D x by move=>hx; exists (G x); exact: hG x hx.
have hOpen a (ha : A a) : norm_domain_interior NX A a := (hf.1 a ha).1.
have [_ [Q [hQ _]]] := hf.
have hJG x : A x ->
    has_norm_higher_differential NX ew WN A G i x (J i (Q x)).
  move=>hx.
  have hGroup := @norm_higher_differential_grouping R X Y NX NY hNX
    Z ev ZN hZ q W ew WN J K hJ hJN hJK hKJ A f G hGRep i x (J i (Q x)).
  have hActual : has_norm_higher_differential NX ew WN D G i x (J i (Q x)).
    apply: hGroup.2.
    exists (Q x); split; [exact: hQ x hx|reflexivity].
  have hRestrict := @norm_higher_differential_open_restriction R X (Z q) NX (@ZN q)
    hNX hNQ W ew WN hW i D A G hAD hOpen x hx (J i (Q x)).
  exact: hRestrict.1 hActual.
have hTG := @norm_higher_differential_field_postcompose R X (Z q) (Z q)
  NX (@ZN q) NH hNX hNQ hNH W P ew WN ep PN hW hP I T hT hTB
  A G i (fun x=>J i (Q x)) hJG.
rewrite hId in hTG.
move=>x hx z p hz hp.
have hzEq := norm_higher_differential_unique hNX hNY hZ hz (hQ x hx).
have hpEq := norm_higher_differential_unique hNX hNH hP hp (hTG x hx).
rewrite hzEq hpEq.
apply: (@elliptic_grouped_hilbert_factorial_square R X Y (Z q) (P i) (Z (q+i)%N)
  C H hC hH m i q e (@ev q) (@ep i) (@ev (q+i)%N) _ _ hNorm).
by move=>u t; rewrite hT /I hom_identityE hJ.
Qed.
