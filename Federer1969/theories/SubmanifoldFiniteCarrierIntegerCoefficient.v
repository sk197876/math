(** Federer (1969), 4.1.31(2), p. 390:
    on a finite local manifold section
    of positive Hausdorff measure, the scalar
    coefficient of a unit orientation equals
    the natural mass of an integer
    density at a common almost-everywhere point.
    These are internal finite-patch data, not
    extra global hypotheses on the theorem. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import HausdorffClosedCoverAgreement MeasureFiniteClosure
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSpaces CurrentMassSealed
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationFiniteLoneSource CurrentRectifiableSourceUP
  CurrentOpenTotalDensityArithmetic CurrentTotalLoneScalar CurrentFiniteCarrierNormUniqueness
  HausdorffMeasure RectifiableSetUP SubmanifoldBorel BorelRegularMeasureUP
  MeasureRectifiableFiniteUnions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureLpMembershipUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteCarrierCoefficient.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation IT:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation H:=(@hausdorff_measure R IT m).
Local Notation V:=(exterior_power X m).
Local Notation VN:=(@current_vector_mass R h2 n m).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variables A D:set X.
Local Notation AT:=[the topologicalType of set_type (A:set XT)].
Variable eta:AT->real_norm_metric_space hVN.
Variables P T:@current_space R h2 n U hU m.
Variable f:X->V.
Variable p:R.

(** Source for [submanifold_finite_carrier_integer_coefficient]:
    the integer coefficient argument on the
    finite local section in 4.1.31(2),
    p. 390. No boundedness of the
    integer field is needed: the two
    exact variations have equal scalar norms
    by finite nonnegative density uniqueness. *)
Theorem submanifold_finite_carrier_integer_coefficient :
  @is_euclidean_submanifold R n m 1 A ->
  @is_submanifold_orienting_field R h2 n m A eta ->
  @is_measure_m_rectifiable R IT H m A ->
  (0< H A)%E -> A `<=` U ->
  @is_submanifold_orientation_current R h2 n m U hU A eta P ->
  measure_measurable H D -> @is_measure_m_rectifiable R IT H m D -> D `<=` U ->
  (forall x,~D x->f x=0) ->
  is_measure_lp_function H 1%R
    (partial_function_total (fun x=>(f x:real_norm_metric_space hVN))) ->
  @is_current_rectifiable_source R h2 n m U hU f T ->
  measure_almost_everywhere H [set x|exists q:nat,VN (f x)=q%:R] ->
  (@CurrentMass.value R h2 n m U hU T< +oo)%E ->
  0<=p -> T=p*:P -> exists q:nat,p=q%:R.
Proof.
move=>hA hEta hRectA hPositive hAU hP hD hRectD hDU hOff hLp hSource
  hNatural hMass hNonnegative hEqual.
have hH:=@hausdorff_measure_is_measure R IT m.
have hAMeas:=borel_regular_borel_measurable hH
  (@hausdorff_measure_borel_regular R IT m)
  (@euclidean_submanifold_borel R n m 1 A hA).
have [g [hGOff [hGUnit [hGLp hGSource]]]]:=
  @submanifold_orientation_finite_lone_source R h2 n m U hU A eta P
    hA hEta hRectA.2 hP.
pose h:=fun x=>p*:g x.
have hHLp:=@current_total_lone_scalar R X V VN hVN H hH
  (fun x=>(g x:real_norm_metric_space hVN)) p hGLp.
have hHSource:@is_current_rectifiable_source R h2 n m U hU h T.
  rewrite hEqual.
  exact:(@current_open_total_density_scale R h2 n m U hU H hH g P p hGSource).
pose C:=D `|` A.
have hC:measure_measurable H C:=measure_measurable_union hH hD hAMeas.
pose F(i:bool):set X:=if i then D else A.
have hUnion:(\bigcup_i F i)=C.
  apply/seteqP;split.
  - move=>x [i _ hx];case:i in hx *;[by left|by right].
  - move=>x [hx|hx].
    + exists true;first exact:Logic.I;exact:hx.
    + exists false;first exact:Logic.I;exact:hx.
have hRectC:@is_measure_m_rectifiable R IT H m C.
  rewrite -hUnion;apply:(@measure_rectifiable_finite_union R IT
    [the finType of (bool : Type)] H m F hH)=>i;by case:i.
have hCU:C `<=` U.
  move=>x [hx|hx];[exact:@hDU x hx|exact:@hAU x hx].
have hFOff:measure_almost_everywhere H [set x|~C x->f x=0].
  apply:(measure_almost_everywhere_mono hH _ (measure_almost_everywhere_true hH))=>x _ hNot.
  apply:hOff=>hx;apply:hNot;by left.
have hHOff:measure_almost_everywhere H [set x|~C x->h x=0].
  apply:(measure_almost_everywhere_mono hH _ (measure_almost_everywhere_true hH))=>x _ hNot.
  have hNotA:~A x by move=>hx;apply:hNot;by right.
  by rewrite /h (@hGOff x hNotA) scaler0.
have hNorm:=@current_finite_carrier_norm_almost_unique R h2 n m U hU C hC hRectC hCU
  f h T hLp hHLp hFOff hHOff hSource hHSource hMass.
have hNormImp:measure_almost_everywhere H [set x|C x->VN (f x)=VN (h x)].
  exact:(measure_almost_everywhere_on_implication H C
    [set x|VN (f x)=VN (h x)]).1 hNorm.
have hCommon:=measure_almost_everywhere_and hH hNormImp hNatural.
apply:contrapT=>hNone.
have hNull:H A=0%E.
  apply:(measure_null_subset hH _ hCommon)=>x hx [hAt [q hQ]].
  apply:hNone;exists q.
  have hxC:C x by right.
  have hComparison:=hAt hxC.
  have hUnit:VN (h x)=p.
    by rewrite /h (real_seminorm_scale hVN.1) (ger0_norm hNonnegative)
      (@hGUnit x hx) mulr1.
  exact:eq_trans (eq_trans (esym hUnit) (esym hComparison)) hQ.
by rewrite hNull ltxx in hPositive.
Qed.
End FiniteCarrierCoefficient.
