(** Federer (1969), 4.1.31(2), p. 390:
    the earlier integer tangent-density
    characterization supplies a total Hausdorff
    L1 source with natural scalar mass
    almost everywhere. Outside its original
    carrier the total field is zero,
    so the allowed natural value there
    is zero rather than a positive integer. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentSpaces CurrentRectifiableSourceUP RectifiableCurrentCharacterisationUP
  IntegerTangentDensityMassData HausdorffMeasure RectifiableSetUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [integer_tangent_density_integer_mass_source]:
    the scalar integer information used
    for the coefficient postscript of
    4.1.31(2), p. 390, is obtained
    from the actual condition (4)
    of 4.1.28, pp. 385–386.
    No global compactness premise is
    added to this density adapter. *)
Theorem integer_tangent_density_integer_mass_source
    (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T:@current_space R h2 n U hU m) :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  exists A:set (R_n R n),exists g:R_n R n->exterior_power (R_n R n) m,
    measure_measurable (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) A /\
    @is_measure_m_rectifiable R (inner_metric_space (@euclidean_inner_productP R n))
      (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m) m A /\
    (forall x,~A x->g x=0) /\
    is_measure_lp_function (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) 1%R
      (partial_function_total (fun x=>(g x:real_norm_metric_space
        (@current_vector_mass_real_norm R h2 n m)))) /\
    @is_current_rectifiable_source R h2 n m U hU g T /\
    measure_almost_everywhere (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
      [set x|exists q:nat,@current_vector_mass R h2 n m (g x)=q%:R].
Proof.
move=> hT.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose VN:=@current_vector_mass R h2 n m.
have hH:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m.
have [A [g [hA [hRect [hSupport [hOff [hLp [hNorm [hBound [hAction hGeometry]]]]]]]]]]:=
  @integer_tangent_density_mass_data R h2 n m U hU T hT.
have hInteger:measure_almost_everywhere H [set x|exists q:nat,VN (g x)=q%:R].
  apply:(measure_null_subset hH _ hGeometry)=>x hNot.
  have hxA:A x.
    apply:contrapT=>hx;apply:hNot;exists 0%N.
    rewrite (@hOff x hx); exact (real_seminorm_zero
      (@current_vector_mass_real_norm R h2 n m).1).
  split;first exact:hxA.
  move=>[q [hSimple [hQ [hEN hTan]]]];apply:hNot;exists q.
  rewrite /VN (@current_simple_vector_euclidean_norm R h2 n m (g x)
    (fun _=>hSimple));exact:hEN.
exists A,g;split;first exact:hA.
split;first exact:hRect.
split;first exact:hOff.
split;first exact:hLp.
by split.
Qed.
