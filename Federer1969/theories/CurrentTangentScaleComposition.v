(** Federer (1969), 4.3.16, pp. 456–457: composition of the
    positive dilation images used in changing scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormRegularity CurrentSpaces CurrentDilation DeformationTheoremDilation
  CurrentPushforwardSealed CurrentPushforwardMapAgreement CurrentPushforwardDataIndependence
  CurrentProperSupport
  CurrentProperSupportMapAgreement CurrentTangentProperComposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentScaleComposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Dil r hr T := (@current_dilation R h2 n m r hr T).
Local Notation D := (@current_dilation_map R n).
Local Notation I := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation P T f := (@is_current_proper_on_support R h2 n n m Full hFull Full T f I).
Local Notation Push T f hf hp := (@CurrentPushforward.value R h2 n n m Full Full hFull hFull T f I hf hp).

Local Lemma current_dilation_full_proper t (ht : 0 < t) (T : C) : P T (D t).
Proof.
have e := Prop_irrelevance (@current_dilation_image R n t) I.
rewrite -e.
exact: (@current_dilation_proper R h2 n m t ht T).
Qed.
Local Notation hp t ht T := (@current_dilation_full_proper t ht T).

Local Lemma current_dilation_full_image t (ht : 0 < t) (T : C) :
  Dil t ht T = Push T (D t) (@current_dilation_smooth R n t) (hp t ht T).
Proof. exact: current_pushforward_data_independent. Qed.

(** Source for [current_dilation_compose]: the actual composition
    of the dilation images in Federer 4.3.16, p. 456, using the
    proper pushforward law from 4.1.7, p. 359. *)
Lemma current_dilation_compose a b (ha : 0 < a) (hb : 0 < b) (T : C) :
  Dil a ha (Dil b hb T) = Dil (a*b) (mulr_gt0 ha hb) T.
Proof.
have hEq x : Full x -> D (a*b) x = D a (D b x).
  by move=> _; rewrite !current_dilation_mapE scalerA.
have hP := @current_proper_support_map_agreement R h2 n n m Full Full hFull T
  (D (a*b)) (fun x => D a (D b x)) I I hEq (hp (a*b) (mulr_gt0 ha hb) T).
have hS : norm_class_all_orders hN hN Full (fun x => D a (D b x)).
  have -> : (fun x => D a (D b x)) = D (a*b) by
    apply: funext=> x; exact: esym (hEq x Logic.I).
  exact: current_dilation_smooth.
pose B := Push T (D b) (@current_dilation_smooth R n b) (hp b hb T).
rewrite (current_dilation_full_image hb T).
change (Dil a ha B = Dil (a*b) (mulr_gt0 ha hb) T).
rewrite !current_dilation_full_image.
have e := @current_tangent_proper_compose R h2 n n n m T
  (D b) (D a) (@current_dilation_smooth R n b) (@current_dilation_smooth R n a)
  hS (hp b hb T) hP (hp a ha B).
apply: (eq_trans e _).
apply: (@current_pushforward_map_agreement R h2 n n m Full Full hFull hFull
  (fun x => D a (D b x)) (D (a*b)) I I hS (@current_dilation_smooth R n (a*b))
  T hP (hp (a*b) (mulr_gt0 ha hb) T)).
by move=> x hx; exact: esym (hEq x hx).
Qed.

(** Source for [current_dilation_subtract]: linearity of the
    positive dilation image in Federer 4.3.16, p. 456. *)
Lemma current_dilation_subtract r (hr : 0 < r) (S T : C) :
  Dil r hr (S - T) = Dil r hr S - Dil r hr T.
Proof.
have h := @deformation_dilation_linear R h2 n r hr m (-1) T S.
by rewrite !scaleN1r [(-T)+S]addrC [(-Dil r hr T)+_]addrC in h.
Qed.
End CurrentTangentScaleComposition.
