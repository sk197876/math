(** Federer (1969), 2.10.11, p. 176,
    used for the target carrier in 4.1.30,
    p. 388: the image of a
    finite Hausdorff-measurable Euclidean source under
    a Lipschitz map is measurable for the
    same Hausdorff degree. Reuse the already proved
    measurable multiplicity; its nonzero locus is the image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  LipschitzUP HausdorffMeasure MeasureUP PartialFunctionUP PartialFunctionBasic
  ExtendedRealOrderTopology CountablyMeasurableUP CountablyMeasurableFunctions
  CountablyMeasurableNullModification EuclideanFiniteMassMultiplicity
  MappingMultiplicity MappingMultiplicityLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [finite_hausdorff_lipschitz_measurable_image]: the
    target measurability consequence of 2.10.11,
    p. 176, needed in the 4.1.30
    reduction on p. 388. The source
    may have any ambient dimension and actual
    Hausdorff degree; it need not be Borel. *)
Theorem finite_hausdorff_lipschitz_measurable_image (R:realType) n nu m
    (F:R_n R n->R_n R nu) (W:set (R_n R n)):
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F->
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) W->
  (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m W < +oo)%E->
  measure_measurable (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R nu)) m) (F @` W).
Proof.
move=>hLip hW hFinite.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m.
pose N:=@mapping_multiplicity R X Y F W.
pose f:=partial_function_total (fun y=>(N y:extended_real_line R)).
have hMeas:=(@euclidean_finite_mass_multiplicity R n nu m F W hLip hW hFinite).1.
have hNonzero:=@measurable_function_nonzero_locus R Y (extended_real_line R) H hH
  0%E f (@extended_real_zero_closed R) hMeas.
have hSet:partial_function_nonzero_locus 0%E f=F @` W.
  apply/seteqP;split.
  - move=>y [v [hValue hNotZero]].
    change (N y=v) in hValue.
    apply:contrapT=>hNotImage;apply:hNotZero.
    exact:eq_trans (esym hValue) ((@mapping_multiplicity_zero_iff R X Y F W y).2 hNotImage).
  - move=>y hImage;exists (N y);split;first reflexivity.
    move=>hZero;exact:((@mapping_multiplicity_zero_iff R X Y F W y).1 hZero hImage).
by rewrite -hSet.
Qed.
