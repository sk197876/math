(** Federer (1969), 4.2.26, p. 432. A flat current in U
    agrees on the interior of a closed ball in U with
    its ambient image retracted radially to that ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormOpenDomainLaws NormDifferentialUP MetricClosedBalls LipschitzUP
  LipschitzBasic MetricLocalLipschitzComposition RadialBallRetractionUP
  CurrentSpaces
  CurrentSupportGeometry CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzComposition FlatCurrentsUP FlatChainLocalisationTransfer
  NuFlatSelfMapLocality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRadialRetractionLocality.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables (a : X) (r : R).
Hypothesis hPos : 0 < r.
Hypothesis hBall : forall x, NX (x-a) <= r -> U x.
Variable q : X -> X.
Hypothesis hRad : @is_radial_ball_retraction R X
  (@euclidean_inner_product R n) hB a r q.

(** Source for [nu_radial_retract_range]: the image is in
    the closed ball, by the retraction of 3.3.19, p. 303,
    used in the open-domain argument for 4.2.26, p. 432. *)
Lemma nu_radial_retract_range x : NX (q x-a) <= r.
Proof.
have h := radial_ball_retraction_range hRad x.
change (is_true (NX (a-q x) <= r)) in h.
by rewrite -[q x-a]opprB inner_normN.
Qed.

(** Source for [nu_radial_retract_into_open]: the radial
    map sends the full space into the original open U in
    the odd-modulus comparison, Federer 4.2.26, p. 432. *)
Lemma nu_radial_retract_into_open x : Full x -> U (q x).
Proof. by move=> _; exact: (@hBall (q x) (@nu_radial_retract_range x)). Qed.

(** Source for [nu_radial_retract_nonexpanding]: the original
    radial bound one of Federer 3.3.19, p. 303, in the norm
    metric used for currents in 4.2.26, p. 432. *)
Lemma nu_radial_retract_nonexpanding :
  @is_metric_lipschitz_bound R XT XT Full q 1.
Proof.
have h := radial_ball_retraction_nonexpanding hRad.
split; first exact h.1.
move=> x y _ _.
change (is_true (NX (q x-q y) <= 1 * NX (x-y))).
exact: (h.2 x y Logic.I Logic.I).
Qed.

(** Source for [nu_radial_retract_local_lipschitz]: the map
    for the original compact flat image in Federer 4.2.26,
    p. 432 is locally Lipschitz with the radial bound one. *)
Lemma nu_radial_retract_local_lipschitz :
  @is_locally_metric_lipschitz R XT XT Full q.
Proof.
apply: metric_lipschitz_is_local.
exact: metric_lipschitz_of_bound nu_radial_retract_nonexpanding.
Qed.

Local Notation B := [set x : X | NX (x-a) < r].

(** Source for [nu_radial_retract_fixed_open_ball]: the
    radial map is unchanged on the open ball used for the
    local comparison of Federer 4.2.26, p. 432. *)
Lemma nu_radial_retract_fixed_open_ball x : B x -> q x = x.
Proof.
move=> hx; apply: (radial_ball_retraction_fixed hRad).
change (is_true (NX (a-x) <= r)).
by rewrite -[a-x]opprB inner_normN; exact: ltW hx.
Qed.

(** Source for [nu_radial_retract_open_ball_preimage]:
    every exterior ray maps to the boundary sphere, so the
    open ball has no exterior inverse images in the local
    comparison of Federer 4.2.26, p. 432. *)
Lemma nu_radial_retract_open_ball_preimage x : B (q x) -> B x.
Proof.
move=> hx; case: (ltP (NX (x-a)) r)=> // hFar.
pose d := NX (x-a).
have hd : 0 < d := lt_le_trans hPos hFar.
have hd0 : d != 0 := lt0r_neq0 hd.
pose u := d^-1 *: (x-a).
have hInv : 0 < d^-1 by rewrite invr_gt0.
have hUnit : NX u = 1.
  rewrite /u inner_normZ (ger0_norm (ltW hInv)).
  exact: mulVf hd0.
have hRay : a + d *: u = x.
  by rewrite /u scalerA mulfV // scale1r addrCA subrr addr0.
have e := @radial_ball_retraction_ray R X (@euclidean_inner_product R n)
  hB a r q hRad u d hUnit hFar.
rewrite hRay in e.
move: hx; change (NX (q x-a) < r -> B x).
by rewrite e addrAC subrr add0r inner_normZ hUnit mulr1
  (ger0_norm (ltW hPos)) ltxx.
Qed.

Local Notation ident := (fun x : X => x).
Local Notation incImage := (fun (x : X) (_ : U x) => Logic.I).
Local Notation incLocal :=
  (@flat_chain_localisation_identity_lipschitz R n U hU).
Local Notation Inc := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  U Full hU hFull ident incImage incLocal).
Local Notation hQImage := nu_radial_retract_into_open.
Local Notation hQLocal := nu_radial_retract_local_lipschitz.
Local Notation Retract := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full U hFull hU q hQImage hQLocal).
Local Notation hInc T hT := (proj1 (@CurrentFlatLipschitzPushforward.laws
  R h2 n n m U Full hU hFull ident incImage incLocal T hT)).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Flat := (@is_flat_current R h2 n m U hU).

(** Source for [nu_radial_retract_inclusion_difference_support]:
    the difference between a flat current and its radial
    ambient retraction is carried outside the open ball, as
    used in the open-set reduction of Federer 4.2.26, p. 432. *)
Theorem nu_radial_retract_inclusion_difference_support (T : C) (hT : Flat T) :
  spt (T - Retract (Inc T hT) (hInc T hT)) `<=` U `\` B.
Proof.
have hOpenB : @open XT B.
  have e : B = [set x : XT | mdist (a : XT) x < r].
    apply/seteqP; split=> x.
    - change (NX (x-a) < r -> NX (a-x) < r).
      by rewrite -[a-x]opprB inner_normN.
    change (NX (a-x) < r -> NX (x-a) < r).
    by rewrite -[a-x]opprB inner_normN.
  rewrite e; exact: metric_open_ball_open.
have hBU : B `<=` U.
  move=> x hx; exact: (@hBall x (ltW hx)).
have ePush := @current_flat_lipschitz_pushforward_composition R h2 n n n m
  U Full U hU hFull hU ident q incImage hQImage incLocal hQLocal T hT.
rewrite -ePush.
exact (@nu_flat_self_map_local_support R h2 n m U hU B hOpenB hBU
  q (fun x hx => @nu_radial_retract_into_open x (incImage x hx))
  (@metric_local_lipschitz_composition R XT XT XT U Full ident q
    incImage incLocal hQLocal)
  (fun x hx => nu_radial_retract_fixed_open_ball hx)
  (fun x _ hx => nu_radial_retract_open_ball_preimage hx) T hT).
Qed.

(** Source for [nu_radial_retract_inclusion_agrees_near]:
    equality of the original germs at the ball centre in
    the odd-modulus comparison of Federer 4.2.26, p. 432. *)
Corollary nu_radial_retract_inclusion_agrees_near (T : C) (hT : Flat T) :
  ~ spt (T - Retract (Inc T hT) (hInc T hT)) a.
Proof.
move=> hSupp.
have h := @nu_radial_retract_inclusion_difference_support T hT a hSupp.
apply: h.2.
by change (is_true (NX (a-a) < r)); rewrite subrr inner_norm0.
Qed.
End NuRadialRetractionLocality.
