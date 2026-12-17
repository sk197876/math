(** Federer (1969), 4.1.15, pp. 371–373, as used in
    4.3.20, p. 460. Locally flat pushforwards agree when
    the maps agree on the original current support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentEvaluation SmoothTestSpaces CurrentContraction CurrentContractionSupport
  FlatCurrentsUP LipschitzUP CurrentProperSupport
  CurrentLipschitzPushforwardUP CurrentLipschitzPushforwardSealed
  CurrentCommonPushforwardCutoff CurrentFlatLipschitzSupportAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentLipschitzLocalSupportAgreement.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p d : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables (U : set X) (V : set Y).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall y, V y -> norm_domain_interior NY V y).
Variables f g : X -> Y.
Hypotheses (hFI : forall x, U x -> V (f x)) (hGI : forall x, U x -> V (g x))
  (hf : @is_locally_metric_lipschitz R XT YT U f)
  (hg : @is_locally_metric_lipschitz R XT YT U g).
Variable T : @current_space R h2 n U hU d.
Hypothesis hT : @is_locally_flat_current R h2 n d U hU T.
Hypotheses (hpF : @is_current_proper_on_support R h2 n p d U hU V T f hFI)
  (hpG : @is_current_proper_on_support R h2 n p d U hU V T g hGI).
Local Notation Push f hI hf hp := (@CurrentLipschitzPushforward.value R h2 n p d U V
  hU hV f hI hf T hT hp).
Local Notation Law f hI hf hp := (@CurrentLipschitzPushforward.laws R h2 n p d U V
  hU hV f hI hf T hT hp).

(** Source for [current_lipschitz_local_support_agreement]: the
    support comparison for the retraction in Federer 4.1.15,
    pp. 371–373, localized using the common compact cutoff of
    4.1.14, p. 371. *)
Theorem current_lipschitz_local_support_agreement :
  (forall x, @current_support R h2 n U hU d T x -> f x = g x) ->
  Push f hFI hf hpF = Push g hGI hg hpG.
Proof.
move=> hEq; apply: (@current_values_extensional R h2 p d V hV)=> phi.
have [gamma hPlateau] := @current_common_pushforward_cutoff R h2 n p d
  U V hU hV f hFI T T hpF hpF phi.
have hF : @is_current_lipschitz_pushforward_cutoff R h2 n p d U V hU hV T f phi gamma.
  move=> x hx hPhi; exact: hPlateau x (or_introl hx) hPhi.
have hG : @is_current_lipschitz_pushforward_cutoff R h2 n p d U V hU hV T g phi gamma.
  move=> x hx hPhi; apply: (hF x hx).
  by rewrite (hEq x hx).
pose a := smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma.
pose S := @current_contraction R h2 n 0%N d U hU a T.
pose hS := hT gamma.
have hE x : @current_support R h2 n U hU d S x -> f x=g x.
  move=> hx; apply: hEq.
  exact: (@current_contraction_support_subset R h2 n 0%N d U hU a T x hx).
have hAgree := @current_flat_lipschitz_support_agreement R h2 n p d U V hU hV
  f g hFI hGI hf hg S hS hE.
have hQ := (Law f hFI hf hpF).2 phi gamma hS hF.
have hP := (Law g hGI hg hpG).2 phi gamma hS hG.
by rewrite hQ hP hAgree.
Qed.
End CurrentLipschitzLocalSupportAgreement.
