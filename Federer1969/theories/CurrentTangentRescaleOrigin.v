(** Federer (1969), 4.3.16, p. 456. The original affine
    rescaling is the dilation of the current translated to the origin. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentEvaluation CurrentTranslations CurrentDilation EuclideanAdditiveGroup SmoothTestSpaces SmoothTestEvaluation
  CurrentTangentRescaling.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentRescaleOrigin.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation Rescale i b r hr Q := (@current_tangent_rescale R h2 i d b r hr Q).

(** Source for [current_tangent_rescale_at_zero]: the rescaling
    at the origin in Federer 4.3.16, p. 456, is the original
    dilation, since translation by zero fixes every test form. *)
Lemma current_tangent_rescale_at_zero n r (hr : 0 < r) (Q : C n) :
  Rescale n 0 r hr Q = @current_dilation R h2 n d r hr Q.
Proof.
rewrite /current_tangent_rescale oppr0.
congr (@current_dilation R h2 n d r hr _).
apply: (@current_values_extensional R h2 n d (Full n) (hFull n))=> psi.
rewrite current_translation_pushforward_action.
congr (@current_value R h2 n (Full n) (hFull n) d Q _).
apply: (smooth_test_values_extensional (@current_smooth_space_laws R h2 n (Full n) (hFull n) d))=> x hx.
change (@current_test_value R h2 n (Full n) (hFull n) d
  (@current_translation_test R h2 n d 0 psi) x =
  @current_test_value R h2 n (Full n) (hFull n) d psi x).
by rewrite current_translation_test_values /euclidean_translation add0r.
Qed.

(** Source for [current_tangent_rescale_translate]: recentering at
    zero in the dilation limit of Federer 4.3.18, p. 458. *)
Lemma current_tangent_rescale_translate n (b : X n) r (hr : 0 < r) (Q : C n) :
  Rescale n b r hr Q = Rescale n 0 r hr (@current_translation_pushforward R h2 n d (-b) Q).
Proof. by rewrite current_tangent_rescale_at_zero. Qed.
End CurrentTangentRescaleOrigin.
