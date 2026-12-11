(** Federer (1969), 4.2.17, p. 415, the retraction used in the proof of
    the compactness theorem: "Let f be a Lipschitzian function retracting
    some bounded neighborhood of K in R^n onto K."  The proof pushes the
    currents of the deformation theorem 4.2.9 forward by f (4.1.14,
    p. 371) and uses "T = f_# T".
    Formal reading.  The Lipschitz neighbourhood retraction r of 4.1.29,
    p. 386, is restricted to a closed tube {x : dist(x, K) <= delta}
    inside its domain and extended by 2.10.43, p. 201 (Kirszbraun), to a
    Lipschitz map g of R^n into R^n with the same constant L.  Then
    g x = x for x in K and g x is in K whenever dist(x, K) <= delta.
    The image g_# T of a flat current T (4.1.14) is
    [flat_compactness_push]; it is additive, commutes with the boundary
    operator, satisfies spt g_# T c g(spt T) and
    M(g_# T) <= L^m M(T), equals T when g is the identity on spt T, and
    preserves rectifiability (4.1.14, 4.1.15, 4.1.24). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic KirszbraunExtensionUP
  KirszbraunExtension EuclideanSubmanifoldUP SmoothCompactSet CurrentSpaces
  CurrentBoundary CurrentMassSealed FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary RectifiableCurrentApproximationUP
  RectifiableCurrentBasic IntegralCurrentClassesUP
  CurrentLipschitzCompactImage CurrentCompactClosedTubeInside
  EuclideanClosedSupportTube CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentNormalLipschitzMassBound RectifiableCurrentPushforward
  LipschitzNeighbourhoodRetractUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessRetraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation Flat p T := (@is_flat_current R h2 n p Full hFull T).
Local Notation Rectifiable p T :=
  (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [flat_compactness_retraction_exists]: Federer 4.2.17,
    p. 415, "Let f be a Lipschitzian function retracting some bounded
    neighborhood of K in R^n onto K": the retraction of 4.1.29, p. 386,
    restricted to a closed tube about K inside its domain and extended
    by 2.10.43, p. 201, to a Lipschitz map of R^n. *)
Lemma flat_compactness_retraction_exists (K : Index) : Retract K ->
  exists (g : X -> X) (L delta : R), [/\ 0 < L, 0 < delta,
    @is_metric_lipschitz_bound R XT XT setT g L,
    (forall x, smooth_compact_carrier K x -> g x = x) &
    (forall x, tube (smooth_compact_carrier K) delta x ->
      smooth_compact_carrier K (g x))].
Proof.
move=> [W [r [hG hLip]]].
have hKW := @metric_neighbourhood_retraction_contains R XT Full
  (smooth_compact_carrier K) W r hG.
have hRange := @metric_neighbourhood_retraction_range R XT Full
  (smooth_compact_carrier K) W r hG.
have hFixed := @metric_neighbourhood_retraction_fixed R XT Full
  (smooth_compact_carrier K) W r hG.
have hWOpen : @open XT W.
  have [O [hO ->]] := @metric_neighbourhood_retraction_relative_open R XT
    Full (smooth_compact_carrier K) W r hG.
  exact: (openI (@openT XT) hO).
have hW : forall x, W x -> norm_domain_interior NX W x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hWOpen hx).
pose KW := @current_compact_index_in_open R n Full W K hKW.
have [delta [hdelta hTube]] :=
  @current_compact_closed_tube_inside_exists R n W hW KW.
have [L [hL hBound]] := hLip.
pose A := tube (smooth_compact_carrier K) delta.
have hAW : A `<=` W := hTube.
have hInner : @is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R n)) A r L.
  split; first exact: hBound.1.
  move=> x y hx hy.
  change (is_true (NX (r x - r y) <= L * NX (x - y))).
  exact: hBound.2 x y (hAW x hx) (hAW y hy).
pose g := @euclidean_lipschitz_extension R n n A r L hInner.
have hg := @euclidean_lipschitz_extension_specification R n n A r L hInner.
have hAgree : forall x, A x -> g x = r x :=
  kirszbraun_extension_agreement_law hg.
have hGlobal := kirszbraun_extension_bound_law hg.
exists g, L, delta; split.
- exact: hL.
- exact: hdelta.
- split; first exact: hGlobal.1.
  move=> x y _ _.
  change (is_true (NX (g x - g y) <= L * NX (x - y))).
  exact: hGlobal.2 x y Logic.I Logic.I.
- move=> x hx.
  have hxA : A x := euclidean_closed_support_tube_includes (ltW hdelta) hx.
  by rewrite (hAgree x hxA); exact: hFixed x hx.
- by move=> x hx; rewrite (hAgree x hx); exact: hRange x (hAW x hx).
Qed.

Variable g : X -> X.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT XT Full g.
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push p T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p Full Full hFull hFull
    g hImage hLocal T hT).

(** Source for [flat_compactness_push]: the image g_# T of a flat current
    T under the Lipschitz map g, Federer 4.1.14, p. 371, as used in
    4.2.17, p. 415 ("f_# P", "f_# Q", "f_# S"); it is 0 on currents
    which are not flat. *)
Definition flat_compactness_push (p : nat) (T : C p) : C p :=
  match pselect (Flat p T) with
  | left hT => Push p T hT
  | right _ => 0
  end.

(** Source for [flat_compactness_push_value]: Federer 4.1.14, p. 371:
    on a flat current, [flat_compactness_push] is the image g_# T,
    whatever proof of flatness is used. *)
Lemma flat_compactness_push_value p (T : C p) (hT : Flat p T) :
  flat_compactness_push T = Push p T hT.
Proof.
rewrite /flat_compactness_push; case: pselect=> [h|//].
exact: current_flat_lipschitz_pushforward_proof_independent.
Qed.

(** Source for [flat_compactness_push_add]: Federer 4.1.14, p. 371:
    g_# is linear on flat currents. *)
Lemma flat_compactness_push_add p (T S : C p) : Flat p T -> Flat p S ->
  flat_compactness_push (T + S) =
    flat_compactness_push T + flat_compactness_push S.
Proof.
move=> hT hS.
rewrite -{1}(scale1r T).
rewrite (flat_compactness_push_value (flat_current_linear_combination 1 hT hS)).
rewrite current_flat_lipschitz_pushforward_linear scale1r.
by rewrite (flat_compactness_push_value hT) (flat_compactness_push_value hS).
Qed.

(** Source for [flat_compactness_push_sub]: Federer 4.1.14, p. 371:
    g_# (T - S) = g_# T - g_# S for flat currents T, S. *)
Lemma flat_compactness_push_sub p (T S : C p) : Flat p T -> Flat p S ->
  flat_compactness_push (T - S) =
    flat_compactness_push T - flat_compactness_push S.
Proof.
move=> hT hS.
have hD : Flat p (T - S).
  have -> : T - S = (-1) *: S + T by rewrite scaleN1r addrC.
  exact: flat_current_linear_combination.
rewrite (flat_compactness_push_value hD) (flat_compactness_push_value hT).
rewrite (flat_compactness_push_value hS).
exact: current_flat_lipschitz_pushforward_subtract.
Qed.

(** Source for [flat_compactness_push_boundary]: Federer 4.1.14, p. 371:
    the boundary of g_# T is g_# of the boundary of T, for flat T. *)
Lemma flat_compactness_push_boundary p (T : C p.+1) : Flat p.+1 T ->
  flat_compactness_push (bd p T) = bd p (flat_compactness_push T).
Proof.
move=> hT.
have hB : Flat p (bd p T) := flat_current_boundary hT.
rewrite (flat_compactness_push_value hB) (flat_compactness_push_value hT).
by rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n p Full
  Full hFull hFull g hImage hLocal T hT hB).
Qed.

(** Source for [flat_compactness_push_support]: Federer 4.1.14, p. 371:
    spt g_# T is contained in g(spt T) for flat T. *)
Lemma flat_compactness_push_support p (T : C p) : Flat p T ->
  spt p (flat_compactness_push T) `<=` g @` spt p T.
Proof.
move=> hT; rewrite (flat_compactness_push_value hT).
exact: current_flat_lipschitz_pushforward_support.
Qed.

(** Source for [flat_compactness_push_mass]: Federer 4.1.14, p. 371:
    M(g_# T) <= L^p M(T) for a flat current T of finite mass and a
    Lipschitz constant L of g. *)
Lemma flat_compactness_push_mass p (T : C p) (L : R) :
  Flat p T -> (M p T < +oo)%E ->
  @is_metric_lipschitz_bound R XT XT setT g L ->
  (M p (flat_compactness_push T) <= (L ^+ p)%:E * M p T)%E.
Proof.
move=> hT hTM hL.
rewrite (flat_compactness_push_value hT).
have [J hJ] := hT.
have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 n n p Full Full
  hFull hFull g hImage hLocal T hT).2 J hJ.
exact: (@current_flat_lipschitz_image_mass_bound R h2 n n p Full Full
  hFull hFull g hImage hLocal J T _ L hJ hTM hImg
  (metric_lipschitz_bound_restrict (fun x _ => Logic.I) hL)).
Qed.

(** Source for [flat_compactness_push_fixed]: Federer 4.2.17, p. 415,
    "T = f_# T": g_# T = T for a flat current T when g is the identity
    on spt T, by 4.1.15, p. 372, and 4.1.14, p. 371. *)
Lemma flat_compactness_push_fixed p (T : C p) : Flat p T ->
  (forall x, spt p T x -> g x = x) -> flat_compactness_push T = T.
Proof.
move=> hT hAgree.
have hIdBound : @is_metric_lipschitz_bound R XT XT Full (fun x : X => x) 1.
  by split; [exact: ler01|move=> x y _ _; rewrite mul1r].
have hIdLocal := metric_lipschitz_is_local (metric_lipschitz_of_bound hIdBound).
rewrite (flat_compactness_push_value hT).
rewrite (@current_flat_lipschitz_support_agreement R h2 n n p Full Full
  hFull hFull g (fun x : X => x) hImage hImage hLocal hIdLocal T hT hAgree).
exact: current_flat_lipschitz_identity_pushforward.
Qed.

(** Source for [flat_compactness_push_rectifiable]: Federer 4.1.24,
    p. 380, "f_# R_(m,K)(U) c R_(m,f(K))(V)": g_# maps rectifiable
    currents to rectifiable currents. *)
Lemma flat_compactness_push_rectifiable p (T : C p) :
  Rectifiable p T -> Rectifiable p (flat_compactness_push T).
Proof.
move=> [J hJ].
have hT : Flat p T.
  by exists J; exact: rectifiable_current_flat_supported hJ.
rewrite (flat_compactness_push_value hT).
exists (@current_lipschitz_compact_image R n n Full Full hFull g hImage
  hLocal J).
exact: rectifiable_current_lipschitz_pushforward hJ.
Qed.

End FlatCompactnessRetraction.
