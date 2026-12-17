(** Federer (1969), 4.1.7, p. 359. A smooth map proper on the
    entire source pulls a test form back to a compact test form.
    The whole-domain test action applies to the time inclusions
    of 4.3.18, p. 459, and the coordinate swap of 4.3.20, p. 460. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormRegularity
  AlternatingForms ProperMapUP SmoothCompactSet SmoothFunctionSpaceUP SmoothFunctionSpaceLaws SmoothTestSpaces SmoothTestEvaluation
  SmoothTestCompactRepresentation
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation
  CurrentProperSupport CurrentPushforwardSealed SmoothFormPullbackSealed SmoothFormPullbackSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentWholeProperPullbackTest.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation A i := (A_m (X i) R^o m).
Local Notation NA i := (@current_form_comass R h2 i m).
Local Notation hNA i := (@current_form_comass_real_norm R h2 i m).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (NX i) x).
Local Notation Range := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation E i := (@current_smooth_space R h2 i (Full i) (hFull i) m).
Local Notation D i := (@current_test_space R h2 i (Full i) (hFull i) m).
Local Notation EV i := (@current_smooth_value R h2 i (Full i) (hFull i) m).
Local Notation TV i := (@current_test_value R h2 i (Full i) (hFull i) m).
Local Notation hE i := (@current_smooth_space_laws R h2 i (Full i) (hFull i) m).
Local Notation inc i := (smooth_test_inclusion (hE i)).
Variable f : X n -> X p.
Hypothesis hf : norm_class_all_orders (hNX n) (hNX p) (Full n) f.
Local Notation pb := (@SmoothFormPullback.operator R h2 n p m (Full n) (Full p) (hFull n) (hFull p) f Range hf).

(** Source for [current_whole_proper_pullback_test]: the
    compact pullback in the test action of Federer (1969),
    4.1.7, p. 359. *)
Lemma current_whole_proper_pullback_test (phi : D p) :
  @is_proper_map (XT n) (XT p) f -> exists psi : D n, inc n psi = pb (inc p phi).
Proof.
move=> hp.
have [K hK] := smooth_test_support_bound (hE p) phi.
pose A0 := f @^-1` smooth_compact_carrier K.
pose J := @Build_smooth_compact_set R (X n) (NX n) (hNX n) (Full n) A0 (subsetT A0)
  (hp _ (smooth_compact_is_compact K)).
pose Q := pb (inc p phi).
have hOff x : ~smooth_compact_carrier J x -> EV n Q x=0.
  exact: (@smooth_form_pullback_zero_off_compact R h2 n p m (Full n) (Full p) (hFull n) (hFull p)
    f Range hf (inc p phi) K hK x Logic.I).
have [psi [hPsi _]] := @smooth_test_represents_with_support R (X n) (A n) (NX n) (NA n)
  (hNX n) (hNA n) (Full n) (E n) (EV n) (hE n) J (EV n Q)
  (smooth_function_evaluation_smooth (hE n) Q) hOff.
exists psi; apply: (smooth_function_extensional (hE n))=> x hx.
exact: (@hPsi x hx).
Qed.

(** Source for [current_whole_pullback_action]: the actual
    pushforward action in Federer (1969), 4.1.7, p. 359. *)
Lemma current_whole_pullback_action (S : C n) (phi : D p) (psi : D n)
    (hp : @is_current_proper_on_support R h2 n p m (Full n) (hFull n) (Full p) S f Range) :
  inc n psi = pb (inc p phi) ->
  @current_value R h2 p (Full p) (hFull p) m
    (@CurrentPushforward.value R h2 n p m (Full n) (Full p) (hFull n) (hFull p) S f Range hf hp) phi =
  @current_value R h2 n (Full n) (hFull n) m S psi.
Proof.
move=> e.
apply: (@CurrentPushforward.laws R h2 n p m (Full n) (Full p) (hFull n) (hFull p) S f Range hf hp phi psi).
exists (Full n); split; first exact: openT.
split; first exact: subsetT _.
split; first exact: subset_refl.
by move=> x _; change (EV n (inc n psi) x = EV n (pb (inc p phi)) x); rewrite e.
Qed.
End CurrentWholeProperPullbackTest.
