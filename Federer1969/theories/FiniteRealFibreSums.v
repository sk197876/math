(** Federer (1969), 2.1.1(4), p. 52,
    and 2.4.4(4), p. 82, used
    in 4.1.30, p. 388: on
    a finite fibre the signed numerical
    sum and the unit-atom integral are
    the same finite real sum. Empty
    fibres and signed coefficients remain allowed. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  ExtendedRealPartial NonnegativeSum NumericalSum PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureCharacteristicIntegral MeasureIntegralGraphEquivalence
  SummableRealFunctionUP FiniteSignedRealIntegral FiniteScalarIntegralFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_real_numerical_sum]: the finite
    signed case of 2.1.1(4), p. 52,
    in the full-fibre calculation for
    4.1.30, p. 388. Finite real
    variations are both finite, so their
    original partial difference is defined. *)
Theorem finite_real_numerical_sum (R:realType) (X:choiceType)
    (F:{fset X}) (r:X->R):
  numerical_sum [set x|x \in F] (fun x=>(r x)%:E)=
    Some ((\sum_(x<-F) r x)%:E).
Proof.
have hPositive:nonnegative_sum [set x|x \in F]
    (fun x=>extended_positive_part (r x)%:E)=
      (\sum_(x<-F) Order.max (r x) 0)%:E.
  rewrite nonnegative_sum_finite;last by move=>x _;exact:extended_positive_part_nonnegative.
  transitivity (\sum_(x<-F) (Order.max (r x) 0)%:E).
  - apply:eq_bigr=>x _;by rewrite /extended_positive_part -EFin_max.
  - exact:sumEFin.
have hNegative:nonnegative_sum [set x|x \in F]
    (fun x=>extended_negative_part (r x)%:E)=
      (\sum_(x<-F) Order.max (-r x) 0)%:E.
  rewrite nonnegative_sum_finite;last by move=>x _;exact:extended_negative_part_nonnegative.
  transitivity (\sum_(x<-F) (Order.max (-r x) 0)%:E).
  - apply:eq_bigr=>x _;by rewrite /extended_negative_part /extended_positive_part -EFinN -EFin_max.
  - exact:sumEFin.
rewrite /numerical_sum hPositive hNegative.
change (Some (((\sum_(x<-F) Order.max (r x) 0)-
  (\sum_(x<-F) Order.max (-r x) 0))%:E)=Some ((\sum_(x<-F) r x)%:E)).
congr (Some (_%:E));rewrite -sumrB.
apply:eq_bigr=>x _.
change (Order.max (r x) 0 - Order.max (-r x) 0 = r x).
rewrite !maxEle.
by case: (lerP (r x) 0)=> h1; case: (lerP (-r x) 0)=> h2 /=; lra.
Qed.

(** Source for [finite_unit_atom_subset_integral]: the
    zero-dimensional fibre integral used in
    4.1.30, p. 388, by 2.10.2(1),
    p. 171. The supporting integral calculation
    uses only measurable unit atoms and
    the original finite signed-addition law. *)
Theorem finite_unit_atom_subset_integral (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu) (F:{fset X}) (r:X->R):
  (forall x,x \in F->measure_measurable mu [set x])->
  (forall x,x \in F->mu [set x]=(1:R)%:E)->
  is_measure_subset_integral mu [set x|x \in F] (real_total_integrand r)
    ((\sum_(x<-F) r x)%:E).
Proof.
move=>hMeasurable hMass.
pose chi a:=@CharacteristicFunction.value R X [set a].
have hChi a:=@CharacteristicFunction.laws R X [set a].
have hAtoms a:a \in F->is_measure_integral mu
    (real_total_integrand (chi a)) (1:R)%:E.
  move=>ha.
  have hI:=@measure_characteristic_integral R X mu hm [set a]
    (chi a) (hChi a) (hMeasurable a ha).
  by rewrite (hMass a ha) in hI.
have hSum:=@finite_signed_real_combination_integral R X X mu hm (F:seq X)
  chi (fun _=>1%R) r hAtoms.
have hValue:(\sum_(a<-F) r a*1)=(\sum_(a<-F) r a).
  apply:eq_bigr=>a _;by rewrite mulr1.
rewrite hValue in hSum.
apply:(@measure_integral_graph_equivalent R X mu _ _ _ _ hSum)=>x t.
case:(boolP (x \in F))=>hX.
- have hPoint:(\sum_(a<-F) r a*chi a x)=r x.
    apply:(@finite_delta_weighted_values R X (F:seq X) x
      (fun a=>chi a x) r (fset_uniq F) hX).
    + exact: (@characteristic_on_set R X [set x] (chi x) (hChi x) x (erefl x)).
    + move=>a hAX; apply: (@characteristic_off_set R X [set a] (chi a) (hChi a) x)=>hXA.
      by move:hAX;rewrite -hXA eqxx.
  rewrite (@partial_function_zero_extension_on X (extended_real_line R) 0%E
    [set z | z \in F] (real_total_integrand r) x t hX)
    !real_total_integrand_graph hPoint;reflexivity.
- have hPoint:(\sum_(a<-F) r a*chi a x)=0.
    rewrite big_seq;apply:big1=>a ha.
    have hZero:chi a x=0.
      apply: (@characteristic_off_set R X [set a] (chi a) (hChi a) x)=>hXA.
      by move:hX;rewrite hXA ha.
    by rewrite hZero mulr0.
  rewrite (@partial_function_zero_extension_off X (extended_real_line R) 0%E
    [set z | z \in F] (real_total_integrand r) x t (negP hX))
    real_total_integrand_graph hPoint.
  split;exact:esym.
Qed.
