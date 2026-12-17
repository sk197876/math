(** Federer (1969), 4.3.11, p. 449, in degree zero:
    the fibre integral is a finite sum of the actual
    atom weights. The characteristic integral and
    finite signed addition are 2.4.5, p. 83, and
    2.4.4(3)–(4), p. 82. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  RealSubsetIntegralGraph FiniteSignedRealIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_transverse_atom_integral]: the
    single-point integral in the degree-zero formula of
    Federer 4.3.11, p. 449. *)
Lemma slice_transverse_atom_integral (R : realType) (X : choiceType)
    (mu : set X->\bar R) (hm : is_measure mu) (x : X) (a b : R) :
  measure_measurable mu [set x] -> mu [set x]=a%:E ->
  is_measure_integral mu (real_total_integrand (fun y=>if pselect (y=x) then b else 0)) (b*a)%:E.
Proof.
move=> hA eA.
pose chi y := if pselect (y=x) then (1:R) else 0.
have hOne : (0<=(1:R)%:E)%E by rewrite lee_fin ler01.
have h := @measure_nonnegative_constant_subset_integral R X mu [set x] (1:R)%:E hm hA hOne.
rewrite mul1e eA in h.
have hI : is_measure_subset_integral mu [set x] (real_total_integrand (fun _=>1)) a%:E.
  apply: (measure_integral_graph_equivalent _ h)=> y v.
  by rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
have hOn y : y=x -> chi y= 1.
  by move=> hy; rewrite /chi; case: pselect=> he; [|exact: False_rect _ (he hy)].
have hOff y : y<>x -> chi y=0.
  by move=> hy; rewrite /chi; case: pselect=> he; [exact: False_rect _ (hy he)|].
have hIC := (@real_subset_integral_total R X mu [set x] (fun _=>1) chi a%:E hOn hOff).1 hI.
have hB := @real_total_integral_scale R X mu hm chi a b hIC.
have e : (fun y:X=>b*chi y)=(fun y:X=>if pselect (y=x) then b else 0).
  apply: funext=> y; case: (pselect (y=x))=> hy.
  - by rewrite (@hOn y hy) mulr1.
  by rewrite (@hOff y hy) mulr0.
by rewrite e in hB.
Qed.

(** Source for [slice_transverse_finite_atom_integral]:
    the finite supported integral in the degree-zero
    formula of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_finite_atom_integral (R : realType) (X : choiceType)
    (mu : set X->\bar R) (hm : is_measure mu) (I : finType)
    (x : I->X) (c : I->R) (f : X->R) :
  injective x -> (forall i,measure_measurable mu [set x i]) ->
  (forall i,mu [set x i]=(c i)%:E) ->
  measure_almost_everywhere_on mu (~` (x @` setT)) [set y | f y=0] ->
  is_measure_integral mu (real_total_integrand f) (\sum_i c i*f (x i))%:E.
Proof.
move=> hI hmI eM hOff.
pose g i y := if pselect (y=x i) then f (x i) else 0.
have hG i := @slice_transverse_atom_integral R X mu hm (x i) (c i) (f (x i)) (hmI i) (eM i).
have hSum := @finite_signed_real_sum_integral R X I mu hm (index_enum I) g
  (fun i=>f (x i)*c i) (fun i _=>hG i).
have e : \sum_i f (x i)*c i=\sum_i c i*f (x i).
  by apply: eq_bigr=> i _; rewrite mulrC.
rewrite e in hSum.
apply: (@measure_integral_almost_equal R X mu hm _ _ _ hSum).
have hO := (measure_almost_everywhere_on_implication mu _ _).1 hOff.
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hO)=> y hy.
have he : \sum_i g i y=f y.
  case: (pselect ((x @` setT) y))=> [[j _ <-]|h0].
  - rewrite (bigD1 j) //.
    have hZ : \sum_(i | i!=j) g i (x j)=0.
      apply: big1=> i hNE; rewrite /g; case: pselect=> he //.
      exfalso; by have h := @hI j i he; move: hNE; rewrite h eqxx.
    have eG : g j (x j) = f (x j).
      rewrite /g; case: (pselect (x j=x j))=> he.
      + reflexivity.
      + exact: (False_rect _ (he (erefl _))).
    rewrite hZ eG.
    change (f (x j) + 0 = f (x j)).
    exact: addr0.
  rewrite (hy h0); apply: big1=> i _.
  rewrite /g; case: pselect=> he //.
  exfalso; apply: h0; exists i; first exact: Logic.I.
  exact: esym he.
exists (f y)%:E; by split; rewrite real_total_integrand_graph ?he.
Qed.
