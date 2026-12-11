(** Federer (1969), 4.1.30, pp. 387–388:
    test the unqualified simplicity clause in degree
    zero against the literal empty-product definition
    of 1.6.1, pp. 23–24. The zero
    field has empty rectifiable locus and satisfies
    every original field hypothesis. Its actual full
    fibre density is zero on R^0, where
    H^0 has no nonempty null set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorPowers
  SimpleZeroDegree AssociatedSubspace CurrentSpaces CurrentCoefficientNorms SmoothCompactSet
  PartialFunctionUP PartialFunctionBasic MeasureAlmostUP HausdorffMeasure
  HausdorffZeroNullEmpty LipschitzUP LipschitzBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSourceSealed
  CurrentRectifiableZeroField CurrentRectifiableNormalisedImageUP
  CurrentRectifiableNormalisedImageSealed CurrentRectifiableEmptySummands
  CurrentAreaFibreDensitySealed CurrentZeroFibreDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableZeroDegreeSimplicity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X := (R_n R 0%N).
Local Notation XT := (inner_metric_space (@euclidean_inner_productP R 0%N)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation V := (exterior_power X 0%N).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation K := (@smooth_compact_empty R X NX hNX Full).
Local Notation xi := (fun _ : X=>(0:V)).
Local Notation W := (@current_rectifiable_field_locus R 0%N 0%N xi).
Local Notation G := (fun _ : X=>(0:X)).
Local Notation u := (@CurrentRectifiableNormalisedImage.value R 0%N 0%N 0%N W G xi).
Local Notation eta := (@CurrentAreaFibreDensity.value R h2 X 0%N 0%N G u).
Local Notation H := (@hausdorff_measure R XT 0%N).

(** Source for [current_rectifiable_zero_degree_original_hypotheses]: the
    zero field and constant map satisfy exactly
    the field and locally Lipschitz hypotheses of
    4.1.30, p. 387, without a positive-degree assumption. *)
Lemma current_rectifiable_zero_degree_original_hypotheses:
  @is_current_rectifiable_field R h2 0%N 0%N Full K xi /\
  @is_locally_metric_lipschitz R XT XT Full G.
Proof.
split;first exact:(@current_rectifiable_zero_field R h2 0%N 0%N Full K).
apply: (@metric_lipschitz_is_local R XT XT Full G).
apply: (@metric_lipschitz_of_bound R XT XT Full G 0).
exact: least_metric_lipschitz_bound (@metric_lipschitz_constant_map R XT XT Full (0:X)).
Qed.

(** Source for [current_rectifiable_zero_degree_source_value]: the
    original Hausdorff-density current in 4.1.30,
    p. 387, is the actual zero current
    for this field, for every input proof witness. *)
Lemma current_rectifiable_zero_degree_source_value
    (hXi:@is_current_rectifiable_field R h2 0%N 0%N Full K xi):
  @CurrentRectifiableSource.value R h2 0%N 0%N Full hFull K xi hXi=0.
Proof. exact:(@current_rectifiable_zero_source_value R h2 0%N 0%N Full hFull K hXi). Qed.

(** Source for [current_rectifiable_zero_degree_density_zero]: the
    actual full-fibre density in 4.1.30,
    p. 388, is defined and zero everywhere.
    Empty W is handled before any approximate
    differential or Jacobian is requested. *)
Lemma current_rectifiable_zero_degree_density_zero y:
  partial_function_graph eta y (0:V).
Proof.
apply:(@current_zero_fibre_density R h2 X 0%N 0%N G u)=>x.
rewrite current_rectifiable_zero_locus.
exact:current_rectifiable_empty_normalised_image.
Qed.

(** Source for [current_rectifiable_zero_degree_simplicity_counterexample]: the
    literal unconditional simplicity sentence of 4.1.30,
    p. 388, cannot hold in degree zero.
    The failure is at every target point,
    so no H^0-null modification repairs it. *)
Theorem current_rectifiable_zero_degree_simplicity_counterexample:
  ~measure_almost_everywhere H [set y|exists v:V,
    partial_function_graph eta y v /\ simple v].
Proof.
have hNotSimple:~simple (0:V).
  have hScalar:=@scalar_not_simple R X 0%R.
  rewrite linear0 in hScalar.
  apply:hScalar;by rewrite eq_sym oner_eq0.
move=>hAlmost.
pose P:=[set y|exists v:V,partial_function_graph eta y v /\ simple v].
have hEmpty:~` P=set0:=@hausdorff_zero_null_set_empty R XT (~` P) hAlmost.
have hOutside:(~` P) (0:X).
  move=>[v [hValue hSimple]].
  have hZero:=partial_function_single_valued
    (current_rectifiable_zero_degree_density_zero (0:X)) hValue.
  apply:hNotSimple;by rewrite hZero.
have hImpossible:set0 (0:X) by rewrite -hEmpty.
exact:hImpossible.
Qed.
End RectifiableZeroDegreeSimplicity.
