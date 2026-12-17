(** Federer (1969), 4.3.10, pp. 447–448: add the two
    integrals on each closed ball and take out the
    constant factor from the time integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralAddition MeasureIntegralGraphEquivalence MeasureIntegralComparison
  ExtendedRealOrderTopology ExtendedRealPartial PartialExtendedArithmetic
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  MeasureSubsetConstantIntegral MeasureDensityNullSets
  TotalNonnegativeExtendedScaleIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [slice_holder_subset_add]: addition of the
    two midpoint-ball bounds in Federer 4.3.10, p. 448,
    by 2.4.4(4), p. 82, and the zero extension of 2.4.10,
    p. 85. The same argument applies to the time terms. *)
Lemma slice_holder_subset_add (R : realType) (X : choiceType) (mu : set X -> \bar R)
    (hm : is_measure mu) (A : set X) (f g : partial_function X (extended_real_line R)) a b :
  is_measure_subset_integral mu A f a -> is_measure_subset_integral mu A g b ->
  adde_def a b -> is_measure_subset_integral mu A (partial_extended_function_add f g) (a+b).
Proof.
move=> hf hg hab.
have hAdd : extended_add a b = Some (a+b) by rewrite /extended_add hab.
have hS := measure_integral_add hm hf hg hAdd.
rewrite /is_measure_subset_integral.
apply: (measure_integral_graph_equivalent _ hS)=> x z.
rewrite partial_extended_function_add_graph.
case: (pselect (A x))=> hx.
- rewrite (@partial_function_zero_extension_on _ _ 0 A (partial_extended_function_add f g) x z hx)
    partial_extended_function_add_graph.
  split=> -[u [v [hu [hv he]]]]; exists u,v; repeat split=> //.
  + exact: (@partial_function_zero_extension_on _ _ 0 A f x u hx).1 hu.
  + exact: (@partial_function_zero_extension_on _ _ 0 A g x v hx).1 hv.
  + exact: (@partial_function_zero_extension_on _ _ 0 A f x u hx).2 hu.
  + exact: (@partial_function_zero_extension_on _ _ 0 A g x v hx).2 hv.
- rewrite (@partial_function_zero_extension_off _ _ 0 A (partial_extended_function_add f g) x z hx); split.
  + move=> [u [v [hu [hv he]]]].
    have hu0 := (@partial_function_zero_extension_off _ _ 0 A f x u hx).1 hu.
    have hv0 := (@partial_function_zero_extension_off _ _ 0 A g x v hx).1 hv.
    by move: he; rewrite hu0 hv0 /extended_add /= adde0=> -[<-].
  + move=> ->; exists 0,0; split; first by apply/partial_function_zero_extension_off.
    split; first by apply/partial_function_zero_extension_off.
    by rewrite /extended_add /= adde0.
Qed.

(** Source for [slice_holder_subset_nonnegative_scale]: the
    fixed time and Lebesgue factors in 4.3.10, pp. 447–448,
    with the scalar multiplication of 2.4.4(3), p. 82. *)
Lemma slice_holder_subset_nonnegative_scale (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (A : set X)
    (f : X -> extended_real_line R) a c :
  (forall x, A x -> 0 <= f x) -> 0 <= c ->
  is_measure_subset_integral mu A (partial_function_total f) a ->
  is_measure_subset_integral mu A (partial_function_total (fun x => c*f x)) (c*a).
Proof.
move=> hP hc hi.
pose F x := if pselect (A x) then f x else 0.
have hF : forall x, 0 <= F x.
  by move=> x; rewrite /F; case: pselect=> hx; [exact: hP|exact: lexx].
have hI : is_measure_integral mu (partial_function_total F) a.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  case: (pselect (A x))=> hx.
  - have hFx : F x = f x by rewrite /F; case: pselect.
    rewrite (@partial_function_zero_extension_on _ _ 0 A (partial_function_total f) x z hx).
    by change (f x = z <-> F x = z); rewrite hFx.
  - have hFx : F x = 0 by rewrite /F; case: pselect.
    rewrite (@partial_function_zero_extension_off _ _ 0 A (partial_function_total f) x z hx).
    change (z=0 <-> F x=z).
    by rewrite hFx; split=> ->.
have hM := total_nonnegative_extended_scale_integral hm hF hI hc.
apply: (measure_integral_graph_equivalent _ hM)=> x z.
case: (pselect (A x))=> hx.
- have he : F x = f x by rewrite /F; case: pselect.
  by rewrite (@partial_function_zero_extension_on _ _ 0 A (partial_function_total (fun x => c*f x)) x z hx);
    change (c*F x=z <-> c*f x=z);
    rewrite he.
- have he : F x = 0 by rewrite /F; case: pselect.
  rewrite (@partial_function_zero_extension_off _ _ 0 A (partial_function_total (fun x => c*f x)) x z hx).
  change (c*F x=z <-> z=0).
  by rewrite he mule0; split=> ->.
Qed.
