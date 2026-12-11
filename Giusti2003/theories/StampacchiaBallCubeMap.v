(** Giusti (2003), section 10.4, p. 370. The ball is
    bi-Lipschitz equivalent to a cube for Theorems 2.14 and 10.15.
    Use the gauge of Federer's centred box for the cube norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.
From Federer Require Import RealNormUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness EuclideanCoordinateMetric EuclideanCubeRadius FlatBoxRigidityRetraction.
From Giusti2003 Require Import StampacchiaRadialNormMap.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallCubeMap.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation A := ([ffun _ : 'I_m => (-1:R)] : X).
Local Notation B := ([ffun _ : 'I_m => (1:R)] : X).
Local Notation C := (@box_boundary_gauge R m A B 0).
Local Notation b x := (\big[Num.max/0]_(i < m) Num.norm (x i)).

Local Lemma cube_gaugeE (x : X) : C x = b x.
Proof.
rewrite /box_boundary_gauge; apply: eq_bigr=> i _.
by rewrite !ffunE subr0 sub0r opprK !divr1 maxrN.
Qed.

Local Lemma cube_gauge_nonnegative x : 0 <= C x.
Proof. by rewrite cube_gaugeE; exact: bigmax_ge_id. Qed.

Local Lemma cube_gauge_coordinate (x : X) i : Num.norm (x i) <= C x.
Proof. by rewrite cube_gaugeE; exact: (le_bigmax 0 (fun j => Num.norm (x j)) i). Qed.

Local Lemma cube_gauge_is_norm : is_real_norm C.
Proof.
split; last first.
  move=> x hx; apply/ffunP=> i.
  have hi := cube_gauge_coordinate x i.
  rewrite hx normr_le0 in hi.
  by rewrite ffunE; exact/eqP.
split; first exact: cube_gauge_nonnegative.
- move=> a x; rewrite !cube_gaugeE.
  rewrite (big_morph (fun r : R => Num.norm a*r)
    (fun p q : R => maxr_pMr p q (normr_ge0 a)) (mulr0 _)).
  by apply: eq_bigr=> i _; rewrite ffunE normrM.
move=> x y; rewrite cube_gaugeE; apply: bigmax_le.
- exact: addr_ge0 (cube_gauge_nonnegative x) (cube_gauge_nonnegative y).
move=> i _; rewrite ffunE.
exact: le_trans (ler_normD _ _) (lerD (cube_gauge_coordinate x i) (cube_gauge_coordinate y i)).
Qed.

Local Lemma cube_gauge_le_euclidean x : C x <= N x.
Proof.
rewrite cube_gaugeE; apply: bigmax_le; first exact: inner_norm_nonnegative.
by move=> i _; exact: euclidean_coordinate_norm_bound.
Qed.

Local Lemma euclidean_le_cube_gauge x : N x <= Num.sqrt (m%:R)*C x.
Proof.
exact: euclidean_coordinate_cube_norm_bound (cube_gauge_nonnegative x) (cube_gauge_coordinate x).
Qed.

Local Lemma rad_in_open_cube (x : X) (r : R) :
  0 < r -> C x < r <-> forall i, Num.norm (x i) < r.
Proof.
move=> hr; rewrite cube_gaugeE.
split; first by move=> /bigmax_ltP [_ h] i; exact: h i isT.
by move=> h; apply/bigmax_ltP; split=> // i _; exact: h.
Qed.

Theorem giusti_10_63_ball_cube_lipschitz_equivalence :
  exists F G : X -> X, exists L K : R,
    0 <= L /\ 0 <= K /\ cancel F G /\ cancel G F /\
    (forall x y, N (F x-F y) <= L*N (x-y)) /\
    (forall x y, N (G x-G y) <= K*N (x-y)) /\
    forall r, 0 < r ->
      (forall x, N (F x) < r <-> forall i, Num.norm (x i) < r) /\
      (forall x, (forall i, Num.norm (G x i) < r) <-> N x < r).
Proof.
pose F := @giusti_10_63_radial_norm_map R X C N.
pose G := @giusti_10_63_radial_norm_map R X N C.
pose d := (Num.sqrt (m%:R) : R).
have hd : 0 <= d := sqrtr_ge0 _.
exists F,G,3,((3*d)*d).
split; first exact: ler0n R 3.
split; first exact: mulr_ge0 (mulr_ge0 (ler0n R 3) hd) hd.
split; first exact: giusti_10_63_radial_norm_map_inverse cube_gauge_is_norm hN.
split; first exact: giusti_10_63_radial_norm_map_inverse hN cube_gauge_is_norm.
split.
- have h x : C x <= 1*N x by rewrite mul1r; exact: cube_gauge_le_euclidean.
  move=> x y.
  have h0 := @giusti_10_63_radial_norm_map_lipschitz R X C N 1
    cube_gauge_is_norm hN ler01 h x y.
  by rewrite mulr1 in h0.
split.
- move=> x y.
  have h0 := @giusti_10_63_radial_norm_map_lipschitz R X N C d
    hN cube_gauge_is_norm hd euclidean_le_cube_gauge x y.
  apply: le_trans (euclidean_le_cube_gauge (G x-G y)) _.
  have h1 := le_trans h0 (ler_wpM2l (mulr_ge0 (ler0n R 3) hd)
    (cube_gauge_le_euclidean (x-y))).
  have e K : d*((3*d)*K) = ((3*d)*d)*K.
    by rewrite mulrA [d*(3*d)]mulrC.
  by move: (ler_wpM2l hd h1); rewrite e.
move=> r hr; split=> x.
- rewrite /F (giusti_10_63_radial_norm_map_radius cube_gauge_is_norm hN).
  exact: rad_in_open_cube hr.
rewrite -(rad_in_open_cube (G x) hr) /G (giusti_10_63_radial_norm_map_radius hN cube_gauge_is_norm).
by [].
Qed.
End BallCubeMap.
