(** Federer (1969), 4.3.16–17, pp. 456–458. The actual
    rescaling is the proper smooth image by x ↦ r(x−b),
    composed from the original translation and dilation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormRegularity NormClassOneUP NormLocalLipschitzScalarProduct
  HilbertFormCompactness LipschitzUP LipschitzBasic EuclideanAdditiveGroup
  SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentFiniteMassRepresentation
  CurrentTranslations CurrentDilation DeformationTheoremDilation
  CurrentPushforwardLinear CurrentPushforwardSupport
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSmoothPushforward
  CurrentLipschitzCompactImage CurrentNormalLipschitzMassBound
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentBasic RectifiableCurrentPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentRescaling.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation LocalRect :=
  (@is_locally_rectifiable_current R h2 n Full hFull m).
Variable b : X.
Local Notation tau := (@euclidean_translation R n (-b)).
Local Notation tr := (@current_translation_pushforward R h2 n m (-b)).
Local Notation hImg := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation hSmooth := (@current_translation_smooth R n (-b)).
Local Notation hProper T :=
  (@current_translation_proper R h2 n m (-b) T).

(** Source for [current_tangent_rescale]: the original proper
    image (mu_r composed with tau_{-b})#T in 4.3.16, p. 456. *)
Definition current_tangent_rescale (r : R) (hr : 0 < r) (T : C) : C :=
  @current_dilation R h2 n m r hr (tr T).

(** Source for [current_tangent_rescale_linear]: the rescaling
    in 4.3.16 is linear by the proper pushforward of 4.1.7. *)
Lemma current_tangent_rescale_linear r (hr : 0 < r) c (T S : C) :
  current_tangent_rescale hr (c *: T + S) =
    c *: current_tangent_rescale hr T + current_tangent_rescale hr S.
Proof.
have e := @current_pushforward_linear R h2 n n m Full Full hFull hFull
  tau hImg hSmooth c T S (hProper T) (hProper S) (hProper (c *: T + S)).
change (tr (c *: T + S) = c *: tr T + tr S) in e.
by rewrite /current_tangent_rescale e deformation_dilation_linear.
Qed.

(** Source for [current_tangent_rescale_sub]: the actual difference
    of the two rescalings in the proof of 4.3.17, p. 458. *)
Lemma current_tangent_rescale_sub r (hr : 0 < r) (T S : C) :
  current_tangent_rescale hr (T - S) =
    current_tangent_rescale hr T - current_tangent_rescale hr S.
Proof.
have e := @current_tangent_rescale_linear r hr (-1) S T.
by rewrite !scaleN1r [(-S) + T]addrC
  [(- current_tangent_rescale hr S) + _]addrC in e.
Qed.

(** Source for [current_tangent_rescale_zero]: linearity preserves
    the original zero current in the conclusion of 4.3.17(2). *)
Lemma current_tangent_rescale_zero r (hr : 0 < r) :
  current_tangent_rescale hr 0 = 0.
Proof.
by have h := @current_tangent_rescale_sub r hr 0 0; rewrite !subrr in h.
Qed.

(** Source for [current_tangent_rescale_support]: original support
    under the rescaling of 4.3.16, by the image inclusion of 4.1.7. *)
Lemma current_tangent_rescale_support r (hr : 0 < r) (T : C) :
  spt (current_tangent_rescale hr T) `<=` [set r *: (x - b) | x in spt T].
Proof.
move=> y /(@deformation_dilation_support R h2 n r hr m (tr T)) [z hz <-].
have [x hx ex] := @current_pushforward_support_image R h2 n n m Full Full
  hFull hFull T tau hImg hSmooth (hProper T) z hz.
exists x; first exact hx.
by rewrite -ex /euclidean_translation addrC.
Qed.

(** Source for [current_tangent_translation_lipschitz]: translation
    is an isometry, hence carries the bound one of 4.1.30, p. 387. *)
Local Lemma current_tangent_translation_lipschitz :
  @is_metric_lipschitz_bound R XT XT Full tau 1.
Proof.
split; first exact: ler01.
move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r.
by rewrite /euclidean_translation opprD addrACA subrr add0r.
Qed.
Local Notation hLocal := (metric_lipschitz_is_local
  (metric_lipschitz_of_bound current_tangent_translation_lipschitz)).

(** Source for [current_tangent_translation_rectifiable_mass]: the
    compact translation image is rectifiable by 4.1.24, p. 380,
    and obeys the degree power of its Lipschitz bound in 4.1.30. *)
Local Lemma current_tangent_translation_rectifiable_mass (T : C) :
  Rect T -> Rect (tr T) /\ (M (tr T) <= M T)%E.
Proof.
move=> hTR.
have [hTF hTM] := rectifiable_current_is_flat_finite_mass hTR.
pose P := @CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull tau hImg hLocal T hTF.
have e : P = tr T := @current_flat_lipschitz_pushforward_smooth R h2 n n m
  Full Full hFull hFull tau hImg hLocal T hTF hSmooth (hProper T).
have [K hK] := hTR.
have hFK := @rectifiable_current_flat_supported R h2 n m Full hFull K T hK.
pose L := @current_lipschitz_compact_image R n n Full Full hFull
  tau hImg hLocal K.
have hImage := (@CurrentFlatLipschitzPushforward.laws R h2 n n m
  Full Full hFull hFull tau hImg hLocal T hTF).2 K hFK.
rewrite -e; split.
- exists L; exact: rectifiable_current_lipschitz_pushforward hK.
have hL : @is_metric_lipschitz_bound R XT XT (smooth_compact_carrier K) tau 1.
  exact: (metric_lipschitz_bound_restrict (subsetT _)
    current_tangent_translation_lipschitz).
have h := @current_flat_lipschitz_image_mass_bound R h2 n n m Full Full
  hFull hFull tau hImg hLocal K T P 1 hFK hTM hImage hL.
by rewrite expr1n mul1e in h.
Qed.

(** Source for [current_tangent_rescale_rectifiable]: proper
    rescaling preserves the ordinary rectifiable class by 4.1.24. *)
Lemma current_tangent_rescale_rectifiable r (hr : 0 < r) (T : C) :
  Rect T -> Rect (current_tangent_rescale hr T).
Proof.
move=> hT.
exact: (@deformation_dilation_rectifiable R h2 n r hr m (tr T)
  (current_tangent_translation_rectifiable_mass hT).1).
Qed.

(** Source for [current_tangent_rescale_rectifiable_mass]: the
    exponent m in the mass scaling of 4.2.8, p. 405, supplies
    the small residual at zero density in 4.3.17(2). *)
Lemma current_tangent_rescale_rectifiable_mass r (hr : 0 < r) (T : C) :
  Rect T -> (M (current_tangent_rescale hr T) <= (r ^+ m)%:E * M T)%E.
Proof.
move=> hT.
have [hTr hm] := current_tangent_translation_rectifiable_mass hT.
have hRep := current_finite_mass_representation
  (rectifiable_current_is_flat_finite_mass hTr).2.
rewrite /current_tangent_rescale (@deformation_dilation_mass R h2 n r hr
  m (tr T) hRep).
apply: lee_wpmul2l hm.
by rewrite lee_fin exprn_ge0 ?ltW.
Qed.

(** Source for [current_tangent_rescale_locally_rectifiable]:
    the proper diffeomorphism used in 4.3.17 sends each compact
    rectifiable germ to a compact rectifiable germ. *)
Lemma current_tangent_rescale_locally_rectifiable r (hr : 0 < r) (T : C) :
  LocalRect T -> LocalRect (current_tangent_rescale hr T).
Proof.
move=> hT y _.
pose x := b + r^-1 *: y.
have [S [hS hNear]] := @hT x Logic.I.
exists (current_tangent_rescale hr S); split; first exact:
  current_tangent_rescale_rectifiable hS.
rewrite -current_tangent_rescale_sub => hAt.
have [u hu e] := @current_tangent_rescale_support r hr (T - S) y hAt.
have hx : u = x.
  rewrite /x -e scalerA mulVf ?(lt0r_neq0 hr) ?scale1r //.
  by rewrite addrC subrK.
by apply: hNear; rewrite -hx.
Qed.
End CurrentTangentRescaling.
