(** Federer (1969), 4.1.31(2), p. 390:
    if the original current is locally
    rectifiable, the nonnegative coefficient in
    each local constancy patch is an
    integer. Use the original pointwise germ
    definition, a precompact class-one coordinate
    patch, the actual characterization of 4.1.28
    and exact variation. No global finite
    mass or Hausdorff finiteness is added. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentMassSealed MeasureFiniteClosure
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm InnerMetric InnerNormTopologyAdapters InnerOwnNormTopology
  InnerOwnNormBoundary
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentPointEvaluation
  CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionLocality
  CurrentOpenRestrictionMass IntegralCurrentClassesUP
  EuclideanSubmanifoldUP SubmanifoldBorel SubmanifoldCountablyRectifiable
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldCompactChartUP SubmanifoldCompactChartExistence SubmanifoldCompactChartMeasure
  SubmanifoldOrientationPatchRestriction SubmanifoldConstancyPatchUP
  SubmanifoldHausdorffOpenMass CurrentLocalRectifiableIntegerSource
  CurrentRectifiableSourceUP CurrentRectifiableSourceLoneCutoff
  SubmanifoldFiniteCarrierIntegerCoefficient
  HausdorffMeasure HausdorffClosedCoverAgreement RectifiableSetUP MeasureRectifiableSubset
  BorelRegularMeasureUP TopologicalBorel MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConstancyPatchInteger.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation IT:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H:=(@hausdorff_measure R IT m).
Local Notation V:=(exterior_power X m).
Local Notation VN:=(@current_vector_mass R h2 n m).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable B:set X.
Hypothesis hBU:B `<=` U.
Hypothesis hB:@is_euclidean_submanifold R n m 1 B.
Variable T:@current_space R h2 n U hU m.
Hypothesis hLocalRect:@is_locally_rectifiable_current R h2 n U hU m T.
Variable b:X.
Variable Q:set X.
Variable p:R.
Local Notation QT:=[the topologicalType of set_type (Q:set XT)].
Variable eta:QT->real_norm_metric_space hVN.
Hypothesis hPatch:@is_submanifold_constancy_patch R h2 n j U hU B T b Q p eta.

(** Source for [submanifold_constancy_patch_integer]:
    the integer-multiplicity postscript in
    4.1.31(2), p. 390. Only
    local rectifiability and the original
    independent patch action are assumed.
    The auxiliary mass and finite Hausdorff
    carriers are derived on one smaller
    chart through its original base point. *)
Theorem submanifold_constancy_patch_integer:exists q:nat,p=q%:R.
Proof.
have hbQ:=submanifold_constancy_patch_point hPatch.
have hbB:=@submanifold_constancy_patch_subset R h2 n j U hU B T b Q p eta hPatch b hbQ.
have hH:=@hausdorff_measure_is_measure R IT m.
have [S [V0 [D [g [hV0 [hV0b [hAgree [hMassS [hD [hRectD
    [hGOff [hGLp [hGSource hGNatural]]]]]]]]]]]]]:=
  @current_local_rectifiable_integer_source R h2 n j U hU T b hLocalRect (@hBU b hbB).
have [W [hW [hWb [hWU [hBQ [P [hP hGerm]]]]]]]:=
  submanifold_constancy_patch_test_germ hPatch.
have [T0 [Z0 [phi [psi [C0 [Z [c [r [Phi [F hChart]]]]]]]]]]:=
  @submanifold_compact_coordinate_patch_exists R n m U hU B hBU hB b hbB.
have hC0:@open XT C0:=(@inner_norm_openP R X
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) C0).1
  (compact_coordinate_target_open hChart).
pose O:=C0 `&` (W `&` V0).
have hOpen:@open XT O:=openI hC0 (openI hW hV0).
have hOb:O b.
  split;first exact:compact_coordinate_base hChart.
  by split.
have hOC:O `<=` C0 by move=>x hx;exact:hx.1.
have hOW:O `<=` W by move=>x hx;exact:hx.2.1.
have hOV:O `<=` V0 by move=>x hx;exact:hx.2.2.
have hOU:O `<=` U.
  exact (subset_trans hOC (subset_trans (@subset_closure IT C0)
    (compact_coordinate_target_closure_inside hChart))).
have hO:forall x,O x->norm_domain_interior NX O x.
  move=>x hx;exact:(@norm_domain_interior_neighbourhood R X NX hNX O x).2
    (open_nbhs_nbhs (conj hOpen hx)).
have hOMeas:measure_measurable H O.
  apply:(borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R IT m)).
  apply:open_borel_set.
  exact:(@inner_own_norm_open_iff R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) O).2 hOpen.
pose A:=B `&` O.
pose AT:=[the topologicalType of set_type (A:set XT)].
have hAQ:A `<=` Q.
  move=>x [hxB hxO];rewrite -hBQ;split;[exact:hxB|exact:@hOW x hxO].
pose lift(a:AT):QT:=exist _ (set_val a) (mem_set (@hAQ (set_val a) (set_valP a))).
pose zeta:=fun a:AT=>eta (lift a).
have hZeta:forall (a:AT) (q:QT),set_val a=set_val q->zeta a=eta q.
  move=>a q hValue;have hSame:lift a=q by apply:val_inj;exact:hValue.
  by rewrite /zeta hSame.
have [hOrient hOrientation]:=@submanifold_orientation_patch_restriction
  R h2 n m U hU B W Q eta P hB hW hBQ
  (submanifold_constancy_patch_orientation hPatch) hP O hO hOU hOW zeta hZeta.
have [hAClass hFiniteNorm]:=@submanifold_compact_chart_finite_patch R n m U B b
  T0 Z0 phi psi C0 Z c r Phi F hChart hB O hOpen hOC.
have hFinite:(H A< +oo)%E by rewrite -inner_own_norm_hausdorff.
have hRectA:@is_measure_m_rectifiable R IT H m A.
  split;last exact:hFinite.
  split;first exact:hH.
  exists A;split;first exact:submanifold_countably_rectifiable (leqnn 1) hAClass.
  by rewrite /measure_almost_included setDv;exact:measure_empty hH.
have hNonzero:H A<>0%E.
  exact:(@submanifold_relative_open_hausdorff_nonzero R n m B O b hB hOpen hbB hOb).
have hPositive:(0< H A)%E.
  have hNZ:H A!=0%E by apply/eqP.
  by rewrite lt_neqAle eq_sym hNZ (measure_nonnegative hH A).
have [f [hFOn [hFOff [hFLp hFSource]]]]:=@current_rectifiable_source_lone_cutoff
  R h2 n m U O hU hO hOU g S hOMeas hGLp hGSource.
pose E:=D `&` O.
have hE:measure_measurable H E:=measure_measurable_intersection hH hD hOMeas.
have hRectE:@is_measure_m_rectifiable R IT H m E.
  apply:(@measure_rectifiable_subset R IT H m D E _ hRectD).
  by move=>x hx;exact:hx.1.
have hEO:E `<=` O by move=>x hx;exact:hx.2.
have hFOffE x:~E x->f x=0.
  move=>hNot;case:(pselect (O x))=>hxO;last exact:@hFOff x hxO.
  rewrite (@hFOn x hxO);apply:hGOff=>hxD;exact:hNot (conj hxD hxO).
have hFNatural:measure_almost_everywhere H [set x|exists q:nat,VN (f x)=q%:R].
  apply:(measure_almost_everywhere_mono hH _ hGNatural)=>x [q hQ].
  case:(pselect (O x))=>hxO.
  - exists q;by rewrite (@hFOn x hxO).
  - exists 0%N;by rewrite (@hFOff x hxO) (real_seminorm_zero hVN.1).
pose restriction:=@current_open_restriction R h2 n m O U hO hU hOU.
pose J:=restriction S.
have hJMass:(@CurrentMass.value R h2 n m O hO J< +oo)%E.
  exact:le_lt_trans (@current_open_restriction_mass_bound R h2 n m O U
    hO hU hOU S) hMassS.
have hEqual:J=p*:restriction P.
  apply:(@current_values_extensional R h2 n m O hO)=>alpha.
  pose extension:=@current_open_test_extension R h2 n m O U hO hU hOU.
  have hSupport:@current_test_support R h2 n m U hU (extension alpha) `<=` O.
    rewrite (@CurrentOpenRestrictionLocality.current_open_test_extension_support
      R h2 n m O U hO hU hOU alpha).
    by move=>x hx;exact:hx.1.
  have hFirst:=@hAgree (extension alpha) (subset_trans hSupport hOV).
  have hSecond:=@hGerm (extension alpha) (subset_trans hSupport hOW).
  rewrite linearZ hom_scaleE !current_open_restriction_evaluation.
  exact:eq_trans hFirst hSecond.
exact:(@submanifold_finite_carrier_integer_coefficient R h2 n m O hO A E zeta
  (restriction P) J f p hAClass hOrient hRectA hPositive (fun x hx=>hx.2)
  hOrientation hE hRectE hEO hFOffE hFLp hFSource hFNatural hJMass
  (submanifold_constancy_patch_nonnegative hPatch) hEqual).
Qed.

(** Source for [submanifold_constancy_patch_positive_integer]:
    a positive original patch coefficient
    is a positive integer in the
    rectifiable case of 4.1.31(2), p. 390.
    Positivity is only the stated case
    distinction, not a premise of the
    preceding nonnegative coefficient theorem. *)
Theorem submanifold_constancy_patch_positive_integer:
  0<p->exists q:nat,(0<q)%N /\ p=q%:R.
Proof.
move=>hPositive;have [q hQ]:=submanifold_constancy_patch_integer.
exists q;split;last exact:hQ.
move:hPositive;by rewrite hQ ltr0n.
Qed.
End ConstancyPatchInteger.
