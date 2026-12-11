(** Federer (1969), 4.2.15, p. 412: support of the filling.  The
    statement of 4.2.10 gives a current S with boundary S equal to
    boundary [T restricted to B(a,r)], but not the inclusion
    spt S in B(a,r) used on p. 412.  This file supplies it: the
    restriction of T to B(a,r) has support in B(a,r), and the image of
    S under the 1-Lipschitzian retraction x -> a + phi(x - a) onto
    B(a,r) (phi from 5.2.12, p. 550) keeps the boundary, does not
    increase the mass, and has support in B(a,r), by 4.1.14, p. 371,
    and 4.1.15, pp. 372–373. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentSlicesUP CurrentSupportGeometry
  CurrentSupportAgreement LipschitzUP LipschitzBasic RadialHolderExtension
  FlatCurrentsUP FlatCurrentUnion CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentFlatLipschitzMassDifference CurrentFlatPushforwardZero
  BoundaryRectifiabilityBallSlice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hom_value_zero]: a linear map sends 0 to 0, used
    for the zero current in Federer 4.1.7, p. 356. *)
Lemma hom_value_zero (K : fieldType) (V W : lmodType K) (f : Hom V W) :
  f 0 = 0.
Proof.
have h := hom_linear f 1 0 0; rewrite !scale1r addr0 in h.
by move/eqP: h; rewrite -subr_eq subrr eq_sym => /eqP.
Qed.

Section BallRetraction.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation Flat k := (@is_flat_current R h2 n k Full hFull).
Variable a : X.
Variable r : R.

(** Source for [ball_restriction_support_ball]: the restriction of
    T to B(a,r) has support in B(a,r), Federer 4.1.7, p. 356, as
    used for spt [T restricted to B(a,r)] in 4.2.15, p. 412. *)
Lemma ball_restriction_support_ball k (T : C k)
    (hT : @is_integration_representable_current R h2 n k Full hFull T) x :
  spt k (ball_restriction hT a r) x -> NX (x - a) <= r.
Proof.
pose A : set XT := ball_distance a @^-1` [set t | r < t].
have hA : @open XT A.
  have hD : @open (real_line_metric R) [set t | r < t].
    exact (@open_gt R r).
  exact: (@open_comp XT (real_line_metric R) (ball_distance a) _
    (fun y _ => @ball_distance_continuous R n a y) hD).
have hAgree := @current_support_difference_agreement R h2 n k Full hFull
  (ball_restriction hT a r) 0 A hA.
have hSub : spt k (ball_restriction hT a r - 0) `<=` (Full `&` ~` A).
  apply: hAgree => psi hpsi; rewrite hom_value_zero hom_zeroE.
  apply: current_measurable_restriction_test_outside => z hz /=.
  rewrite /current_slice_closed_sublevel /= leNgt => /negP; apply.
  exact: hpsi hz.
move=> hx; have [_ hxA] : (Full `&` ~` A) x by apply: hSub; rewrite subr0.
by rewrite leNgt; apply/negP => h; apply: hxA.
Qed.

(** Source for [centred_ball_retraction]: the map
    x -> a + phi(x - a), where phi is the retraction of R^n onto
    B(0,r) of Federer 5.2.12, p. 550. *)
Definition centred_ball_retraction (x : X) : X :=
  a + radial_retraction r (x - a).

Hypothesis hr : 0 < r.

(** Source for [centred_ball_retraction_lipschitz_bound]: Lip = 1,
    Federer 5.2.12, p. 550. *)
Lemma centred_ball_retraction_lipschitz_bound :
  @is_metric_lipschitz_bound R XT XT setT centred_ball_retraction 1.
Proof.
split; first exact: ler01.
move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r.
rewrite /centred_ball_retraction opprD addrACA subrr add0r.
have -> : x - y = (x - a) - (y - a) by rewrite opprB addrA subrK.
exact: radial_retraction_lipschitz.
Qed.

(** Source for [centred_ball_retraction_local]: local Lipschitz
    condition required by 4.1.14, p. 371. *)
Lemma centred_ball_retraction_local :
  @is_locally_metric_lipschitz R XT XT Full centred_ball_retraction.
Proof.
apply: metric_lipschitz_is_local; exists 1; split; first exact: ltr01.
exact: centred_ball_retraction_lipschitz_bound.
Qed.

(** Source for [identity_local_lipschitz]: the identity map is
    Lipschitzian, Federer 4.1.15, p. 373. *)
Lemma identity_local_lipschitz :
  @is_locally_metric_lipschitz R XT XT Full (fun x => x).
Proof.
apply: metric_lipschitz_is_local; exists 1; split; first exact: ltr01.
split; first exact: ler01.
by move=> x y _ _; rewrite mul1r.
Qed.

(** Source for [centred_ball_retraction_inner]: the retraction fixes
    B(a,r), Federer 5.2.12, p. 550. *)
Lemma centred_ball_retraction_inner x :
  NX (x - a) <= r -> centred_ball_retraction x = x.
Proof.
move=> hx; rewrite /centred_ball_retraction radial_retraction_inner //.
by rewrite addrC subrK.
Qed.

(** Source for [centred_ball_retraction_ball]: the retraction maps
    into B(a,r), Federer 5.2.12, p. 550. *)
Lemma centred_ball_retraction_ball x :
  NX (centred_ball_retraction x - a) <= r.
Proof.
rewrite /centred_ball_retraction [a + _]addrC addrK.
exact: radial_retraction_ball.
Qed.

Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push k := (@CurrentFlatLipschitzPushforward.value R h2 n n k
  Full Full hFull hFull centred_ball_retraction hImage
  centred_ball_retraction_local).

(** Source for [ball_retraction_filling]: if boundary S = W, S is
    flat with finite mass and spt W lies in B(a,r), then some S'
    satisfies boundary S' = W, M(S') <= M(S) and spt S' in B(a,r).
    This supplies spt S in B(a,r) in Federer 4.2.15, p. 412,
    through 4.1.14, p. 371, and 4.1.15, pp. 372–373. *)
Theorem ball_retraction_filling d (S : C d.+1)
    (hS : Flat d.+1 S)
    (hBS : Flat d (@current_boundary R h2 n d Full hFull S)) :
  (M d.+1 S < +oo)%E ->
  (forall x, spt d (@current_boundary R h2 n d Full hFull S) x ->
    NX (x - a) <= r) ->
  exists S' : C d.+1,
    @current_boundary R h2 n d Full hFull S' =
      @current_boundary R h2 n d Full hFull S /\
    (M d.+1 S' <= M d.+1 S)%E /\
    (forall x, spt d.+1 S' x -> NX (x - a) <= r).
Proof.
move=> hFinite hInside.
exists (Push d.+1 S hS); split; last split.
- rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n d Full Full
    hFull hFull centred_ball_retraction hImage centred_ball_retraction_local
    S hS hBS).
  rewrite (@current_flat_lipschitz_support_agreement R h2 n n d Full Full
    hFull hFull centred_ball_retraction (fun x => x) hImage hImage
    centred_ball_retraction_local identity_local_lipschitz _ hBS).
    exact: current_flat_lipschitz_identity_pushforward.
  by move=> x hx; apply: centred_ball_retraction_inner; exact: hInside.
- have hZero : Flat d.+1 0.
    have h := @flat_current_linear_combination R h2 n d.+1 Full hFull
      (-1) S S hS hS.
    by rewrite scaleN1r addNr in h.
  have hBound := @current_flat_lipschitz_mass_difference_bound R h2 n n d.+1
    Full Full hFull hFull centred_ball_retraction hImage
    centred_ball_retraction_local S 0 hS hZero 1
    centred_ball_retraction_lipschitz_bound.
  rewrite !subr0 expr1n mul1e in hBound.
  rewrite (@current_flat_lipschitz_pushforward_zero R h2 n n d.+1 Full Full
    hFull hFull centred_ball_retraction hImage centred_ball_retraction_local
    hZero) subr0 in hBound.
  exact: hBound hFinite.
- move=> x hx.
  have [y _ <-] := @current_flat_lipschitz_pushforward_support R h2 n n d.+1
    Full Full hFull hFull centred_ball_retraction hImage
    centred_ball_retraction_local S hS x hx.
  exact: centred_ball_retraction_ball.
Qed.
End BallRetraction.
