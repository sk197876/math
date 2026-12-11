(** Giusti (2003), section 10.2, (10.34).
    Translating the ball preserves the compact approximation,
    the signed volume equation and all quadratic moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities Hom HilbertFormCompactness
  NormDifferentialUP EllipticSystemForms SymmetricForms CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification.
From Giusti2003 Require Import BoundaryTranslationTest BoundaryTranslationPatch.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVolumeTranslation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variable z : E.
Local Notation tau := (fun x : E => (z+x : E)).
Local Notation inv := (fun x : E => (-z+x : E)).
Variable U : set E.
Local Notation P := [set x : E | U (tau x)].
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hP : forall x, P x -> norm_domain_interior NX P x).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation D W f := (@current_map_differential R m k W f).
Local Notation dotY := (@euclidean_inner_product R k).

Lemma giusti_10_34_translated_domain : tau @` P = U.
Proof.
apply/seteqP; split=> x.
- by move=> [y hy <-].
move=> hx.
have e : tau (inv x)=x by rewrite addNKr.
exists (inv x); last exact e.
change (U (tau (inv x))).
exact (eq_ind x U hx (tau (inv x)) (esym e)).
Qed.

Lemma giusti_10_34_translated_field_moment
    (V : lmodType R) (dot : V -> V -> R) (hV : is_inner_product dot)
    (f : E -> V) a :
  M U (inner_metric_space hV) f -> I U (fun x => (inner_norm hV (f x))^+2) a ->
  M P (inner_metric_space hV) (fun x => f (tau x)) /\
  I P (fun x => (inner_norm hV (f (tau x)))^+2) a.
Proof.
have h := @giusti_10_1_translation_patch_square_field R m z P V dot hV f a.
by rewrite giusti_10_34_translated_domain in h.
Qed.

Theorem giusti_10_34_translated_dirichlet_test
    (u : X -> Y) (F : X -> H) (theta : X -> Y) a b :
  is_elliptic_system_test U theta ->
  M U YT (fun x => theta x-u x) -> I U (fun x => (NY (theta x-u x))^+2) a ->
  M U HT (fun x => D U theta x-F x) -> I U (fun x => (NH (D U theta x-F x))^+2) b ->
  let phi x := theta (tau x) in
  is_elliptic_system_test P phi /\
  (M P YT (fun x => phi x-u (tau x)) /\ I P (fun x => (NY (phi x-u (tau x)))^+2) a) /\
  (M P HT (fun x => D P phi x-F (tau x)) /\ I P (fun x => (NH (D P phi x-F (tau x)))^+2) b).
Proof.
move=> ht ha hA hb hB phi.
have [hphi hD] := @giusti_10_1_translate_system_test R m k U z hP theta ht.
split; first exact hphi.
split; first exact: (@giusti_10_34_translated_field_moment Y _ hY _ a ha hA).
have [hM hI] := @giusti_10_34_translated_field_moment H _ hH _ b hb hB.
have hAE := @measure_restrict_almost_everywhere_set R E Leb hLeb P.
split.
- apply: (@measurable_function_almost_equal R E HT (mu P) (hm P) _ _ hM).
  apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _ hAE)=> x hx.
  exists (D P phi x-F (tau x)); split; last by [].
  by change (D U theta (tau x)-F (tau x) = D P phi x-F (tau x)); rewrite hD.
apply: (@measure_integral_almost_equal R E (mu P) (hm P) _ _ _ hI).
apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _ hAE)=> x hx.
exists ((NH (D P phi x-F (tau x)))^+2)%:E.
by rewrite !real_total_integrand_graph hD.
Qed.

Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_34_translated_volume_equation (F : X -> H) (g : X -> Y) :
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I U (fun x => a (F x) (D U phi x)) s /\ I U (fun x => dotY (g x) (phi x)) s) ->
  forall psi, is_elliptic_system_test P psi -> exists s : R,
    I P (fun x => a (F (tau x)) (D P psi x)) s /\ I P (fun x => dotY (g (tau x)) (psi x)) s.
Proof.
move=> hW psi hPsi.
have eU : [set x : E | P (inv x)] = U.
  apply/seteqP; split=> x hx.
  - have e : tau (inv x)=x by rewrite addNKr.
    exact (eq_ind (tau (inv x)) U hx x e).
  have e : tau (inv x)=x by rewrite addNKr.
  exact (eq_ind x U hx (tau (inv x)) (esym e)).
have hDom x (hx : P (inv x)) : norm_domain_interior NX [set x : E | P (inv x)] x.
  move: hx.
  change ([set y : E | P (inv y)] x -> norm_domain_interior NX [set y : E | P (inv y)] x).
  rewrite eU.
  exact (@hU x).
have [hPhi hdPhi] := @giusti_10_1_translate_system_test R m k P (-z)%R hDom psi hPsi.
rewrite eU in hPhi hdPhi.
pose phi x := psi (inv x).
have [s [hs hV]] := hW phi hPhi.
have hCh v w := @giusti_10_1_translation_patch_integral R m z P v w.
rewrite giusti_10_34_translated_domain in hCh.
exists s; split.
- apply: (@measure_integral_almost_equal R E (mu P) (hm P) _ _ _ (hCh _ _ hs)).
  apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
  have hxU : U (tau x) := hx.
  have h := @hdPhi (tau x) hxU.
  change (D U phi (tau x) = D P psi (inv (tau x))) in h.
  rewrite addKr in h.
  exists (a (F (tau x)) (D P psi x))%:E.
  by rewrite !real_total_integrand_graph h.
apply: (measure_integral_graph_equivalent _ (hCh _ _ hV))=> x y.
by rewrite !real_total_integrand_graph /phi addKr.
Qed.
End InteriorVolumeTranslation.
