(** Federer (1969), 4.3.16, pp. 456–457. The rescaled chart
    composition uses the actual proper locally Lipschitz images
    of 4.1.14 on the full Euclidean domains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP LipschitzBasic CurrentSpaces
  CurrentProperSupport FlatCurrentsUP CurrentLipschitzPushforwardSealed
  CurrentLipschitzImagesComposition CurrentLipschitzPushforwardBasic
  MetricLocalLipschitzComposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLipschitzComposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p q k : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) k).
Local Notation img i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Lip i j :=
  (@is_locally_metric_lipschitz R (M i) (M j) (Full i)).
Local Notation Flat i :=
  (@is_locally_flat_current R h2 i k (Full i) (hFull i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j k (Full i) (hFull i)
    (Full j) T f (img i)).
Local Notation Push i j f hf T hT hp :=
  (@CurrentLipschitzPushforward.value R h2 i j k (Full i) (Full j)
    (hFull i) (hFull j) f (img i) hf T hT hp).

(** Source for [current_tangent_lipschitz_compose]: the actual
    local Lipschitz composition law of Federer 4.1.14, p. 371,
    used for the chart conjugacy in 4.3.16, p. 456. *)
Lemma current_tangent_lipschitz_compose (T : C n) (f : X n -> X p)
    (g : X p -> X q) (hf : Lip n p f) (hg : Lip p q g)
    (Hfg : Lip n q (fun x => g (f x))) (hT : Flat n T)
    (hpF : Proper n p T f) (hpFG : Proper n q T (fun x => g (f x)))
    (hS : Flat p (Push n p f hf T hT hpF))
    (hpG : Proper p q (Push n p f hf T hT hpF) g) :
  Push p q g hg (Push n p f hf T hT hpF) hS hpG =
  Push n q (fun x => g (f x)) Hfg T hT hpFG.
Proof.
pose hFG := @metric_local_lipschitz_composition R (M n) (M p) (M q)
  (Full n) (Full p) f g (img n) hf hg.
pose S := Push n p f hf T hT hpF.
pose A := Push p q g hg S hS hpG.
pose B := Push n q (fun x => g (f x)) hFG T hT hpFG.
have e := @current_lipschitz_images_composition R h2 n p q k
  (Full n) (Full p) (Full q) (hFull n) (hFull p) (hFull q)
  f g (img n) (img p) hf hg T hT hpFG S A B
  (@CurrentLipschitzPushforward.laws R h2 n p k (Full n) (Full p)
    (hFull n) (hFull p) f (img n) hf T hT hpF)
  (@CurrentLipschitzPushforward.laws R h2 p q k (Full p) (Full q)
    (hFull p) (hFull q) g (img p) hg S hS hpG)
  (@CurrentLipschitzPushforward.laws R h2 n q k (Full n) (Full q)
    (hFull n) (hFull q) (fun x => g (f x)) (img n) hFG T hT hpFG).
apply: (eq_trans (esym e) _).
exact: current_lipschitz_pushforward_data_independent.
Qed.
End CurrentTangentLipschitzComposition.
