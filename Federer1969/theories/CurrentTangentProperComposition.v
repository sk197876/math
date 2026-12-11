(** Federer (1969), 4.3.16, pp. 456–457. Work with the ordinary
    proper pushforwards of the rescaled affine parametrisations.
    The composition law retains the actual maps and currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  InnerNorm HilbertFormCompactness CurrentSpaces CurrentProperSupport
  CurrentPushforwardSealed CurrentPushforwardCompositionParameters
  CurrentPushforwardDataIndependence SmoothFormPullbackComposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperComposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p q k : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) k).
Local Notation image i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Smooth i j :=
  (norm_class_all_orders (hNX i) (hNX j) (Full i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j k (Full i) (hFull i)
    (Full j) T f (image i)).
Local Notation Push i j T f hf hp :=
  (@CurrentPushforward.value R h2 i j k (Full i) (Full j) (hFull i)
    (hFull j) T f (image i) hf hp).

(** Source for [current_tangent_proper_compose]: the actual
    pushforward composition law of 4.1.7, p. 359, aligned with all
    three full-domain presentations in 4.3.16, p. 456. *)
Lemma current_tangent_proper_compose (T : C n) (f : X n -> X p)
    (g : X p -> X q) (hf : Smooth n p f) (hg : Smooth p q g)
    (hGF : Smooth n q (fun x => g (f x)))
    (hpF : Proper n p T f) (hpGF : Proper n q T (fun x => g (f x)))
    (hpG : Proper p q (Push n p T f hf hpF) g) :
  Push p q (Push n p T f hf hpF) g hg hpG =
  Push n q T (fun x => g (f x)) hGF hpGF.
Proof.
pose hI := @current_smooth_composite_image R n p q
  (Full n) (Full p) (Full q) f g (image n) (image p).
have ei : hI = image n := Prop_irrelevance _ _.
have hp : @is_current_proper_on_support R h2 n q k (Full n) (hFull n)
    (Full q) T (fun x => g (f x)) hI by rewrite ei.
have e := @current_pushforward_composition_parameters R h2 n p q k
  (Full n) (Full p) (Full q) (hFull n) (hFull p) (hFull q)
  f g (image n) (image p) hf hg T hp hpF hpG.
apply: (eq_trans (esym e) _).
exact: current_pushforward_data_independent.
Qed.
End CurrentTangentProperComposition.
