(** Federer (1969), 4.3.6, p. 443: keep the compact
    index when passing between U and the ambient space. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet SmoothCompactSetExtensionality CurrentSpaces CurrentBoundary
  CurrentOpenRestriction CurrentOpenRestrictionBoundary CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBoundary
  FlatCurrentsUP FlatChainLocalisationTransfer
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentPushforward RectifiableCurrentOpenNeighbourhood
  IntegralCurrentClassesUP LipschitzNeighbourhoodRetractUP EuclideanSubmanifoldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralOpenClasses.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation hUF := (fun (x : X) (_ : U x) => Logic.I).
Local Notation KF := (@current_compact_index_in_open R N U Full K (fun _ _ => Logic.I)).
Local Notation hKFU := (smooth_compact_in_domain K).
Local Notation KReturn := (@current_compact_index_in_open R N Full U KF hKFU).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation CF d := (@current_space R h2 N Full hFull d).
Local Notation bd d := (@current_boundary R h2 N d U hU).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation RectF d := (@is_rectifiable_current_supported_in R h2 N d Full hFull KF).
Local Notation Int d := (@is_integral_current_supported_in R h2 N U hU d K).
Local Notation IntF d := (@is_integral_current_supported_in R h2 N Full hFull d KF).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation hId := (@flat_chain_localisation_identity_lipschitz R N U hU).
Local Notation push d T hT := (@CurrentFlatLipschitzPushforward.value R h2
  N N d U Full hU hFull (fun x : X => x) hUF hId T hT).
Local Notation res d T := (@current_open_restriction R h2 N d U Full hU hFull hUF T).

(** Source for [slice_integral_ambient_retract]: the original
    neighbourhood of the retract in 4.1.29, p. 386, is open in the
    ambient space since U is open. Used in 4.3.6, p. 443. *)
Lemma slice_integral_ambient_retract :
  @is_metric_lipschitz_neighbourhood_retract R XT U (smooth_compact_carrier K) ->
  @is_metric_lipschitz_neighbourhood_retract R XT Full (smooth_compact_carrier KF).
Proof.
move=> [W [r [hW hLip]]]; exists W, r; split; last exact: hLip.
case: hW=> [[G [hG hGW]] hContains hRange hFixed].
constructor=> //.
have hUOpen : @open XT U.
  rewrite openE=> x hx.
  exact (proj1 (@norm_domain_interior_neighbourhood R X NX hNX U x) (@hU x hx)).
exists (U `&` G); split; first exact: openI hUOpen hG.
by rewrite setTI.
Qed.

(** Source for [slice_integral_open_push_rectifiable]: the image
    inclusion in Federer 4.1.24, p. 380, for the identity inclusion
    used in 4.3.6, p. 443. Its compact index is the same subset. *)
Local Lemma slice_integral_open_push_rectifiable d (T : C d) (hT : Flat d T) :
  Rect d T -> RectF d (push d T hT).
Proof.
move=> hR.
pose J := @current_lipschitz_compact_image R N N U Full hU
  (fun x : X => x) hUF hId K.
have hJ : J = KF.
  apply: smooth_compact_set_extensionality.
  rewrite /J current_lipschitz_compact_image_carrier.
  apply/seteqP; split=> x; first by move=> [y hy <-].
  by move=> hx; exists x.
rewrite -hJ.
exact: (@rectifiable_current_lipschitz_pushforward R h2 N N d U Full hU hFull
  (fun x : X => x) hUF hId K T hT hR).
Qed.

(** Source for [slice_integral_open_push_integral]: apply the
    rectifiable image inclusion to the current and its boundary.
    Federer 4.1.24, pp. 380–381, and 4.1.14, p. 371. *)
Lemma slice_integral_open_push_integral d (T : C d) (hT : Flat d T) :
  Int d T -> IntF d (push d T hT).
Proof.
case: d T hT=> [|d] T hT hI; first exact: slice_integral_open_push_rectifiable hI.
split; first exact: slice_integral_open_push_rectifiable hI.1.
have hB : Flat d (bd d T) := ex_intro _ K (rectifiable_current_flat_supported hI.2).
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 N N d U Full hU hFull
  (fun x : X => x) hUF hId T hT hB).
exact: slice_integral_open_push_rectifiable hI.2.
Qed.

(** Source for [slice_integral_open_restrict_rectifiable]: the restriction
    of distributions in Federer 4.1.1, pp. 345–346, on an open
    neighbourhood of the original compact index preserves the defining
    approximation in 4.1.24, pp. 380–381. *)
Local Lemma slice_integral_open_restrict_rectifiable d (Q : CF d) :
  RectF d Q -> Rect d (res d Q).
Proof.
move=> hQ.
have hK : KReturn = K by apply: smooth_compact_set_extensionality.
have h := @rectifiable_current_open_neighbourhood R h2 N d Full U hFull hU hUF KF hKFU Q hQ.
by rewrite hK in h.
Qed.

(** Source for [slice_integral_open_restrict_integral]: restriction
    in Federer 4.1.1, pp. 345–346, commutes with the boundary
    of 4.1.7, pp. 357–358, by zero extension of test forms.
    The integral class uses rectifiability of the two terms
    as in 4.1.24, p. 381. *)
Lemma slice_integral_open_restrict_integral d (Q : CF d) :
  IntF d Q -> Int d (res d Q).
Proof.
case: d Q=> [|d] Q hQ; first exact: slice_integral_open_restrict_rectifiable hQ.
split; first exact: slice_integral_open_restrict_rectifiable hQ.1.
rewrite -(@current_open_restriction_boundary R h2 N d U Full hU hFull hUF Q).
exact: slice_integral_open_restrict_rectifiable hQ.2.
Qed.
End SliceIntegralOpenClasses.
