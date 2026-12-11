(** Federer 4.1.31(1)–(2), p. 389. Necessity of the omitted local
    finiteness condition for the ordinary integral interpretation in
    part (2). Cut off the coordinate forms of 4.1.6, p. 352, on the
    compact test set and sum their absolute pairings. The conclusion
    uses only the unit length of the field. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading ExteriorIndices FiniteExteriorPowers InnerExteriorPositivity ExteriorNorm
  AlternatingForms AlternatingPairing AlternatingZero CovectorProducts GrassmannCoordinates
  EuclideanCoordinateForms CurrentSpaces CurrentEvaluation CurrentCoefficientNorms SmoothCompactSet
  CurrentConstantFields CurrentScalarCutoffs CurrentScalarCutoffFormTest
  HausdorffMeasure HausdorffClosedCoverAgreement TopologicalBorel BorelRegularMeasureUP
  MeasureUP OpenSubspaceMeasure MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic SummableRealFunctionLattice LatticeL1ApproximationLaws
  DaniellFiniteSums RealTotalCharacteristicBounds SubmanifoldOrientationCurrentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section Necessity.
Variable R : realType.
Variable h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation e := (fun i:Lambda n m => e_lambda (@coordinate_basis R n) (val i)).
Local Notation omega := (@omega_lambda R h2 X n (@euclidean_coordinate_form R n) m).
Local Notation I := (Finite.clone (Lambda n m) _).

(** Source for [oriented_vector_coordinate_bound]: the original
    expansion of 1.4.3, p. 19, and the triangle inequality give the
    exterior length bound needed for 4.1.31, p. 389. *)
Lemma oriented_vector_coordinate_bound (v:V) :
  EN v <= \sum_(i:I) EN (e i) * `|pairing v (omega i)|.
Proof.
pose hN := inner_norm_real_norm (@exterior_inner_productP R h2 X
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
have hExpansion : v = \sum_(i:I) pairing v (omega i) *: e i.
  exact: (@vector_Grassmann_expansion R h2 X n m (@coordinate_basis R n)
    (@euclidean_coordinate_form R n) (@coordinate_basisP R n) (@euclidean_coordinate_form_dual R n) v).
rewrite {1}hExpansion.
apply: le_trans (@real_seminorm_sum R V EN hN.1 I (fun i => pairing v (omega i) *: e i)) _.
apply: ler_sum => i _; by rewrite exterior_norm_scale mulrC.
Qed.

Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Local Notation BT := [the topologicalType of set_type (B:set XT)].
Local Notation H := (@hausdorff_measure R XT m).
Local Notation tau := (@open_subspace_measure R XT B H).
Variable zeta : BT -> real_norm_metric_space hVN.
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation Tval := (@current_test_value R h2 n U hU m).

(** Source for [oriented_hausdorff_test_integrals_require_local_finiteness]:
    the ordinary integral in Federer 4.1.31(1), p. 389, and its notation
    on p. 391. If every compact test has a finite integral against a
    unit vector field, the carrier has finite Hausdorff measure on each
    compact subset of the open domain. Apply 2.4.4(8), p. 82, to the
    finite family of cutoff coordinate forms. *)
Theorem oriented_hausdorff_test_integrals_require_local_finiteness :
  (forall b:BT, EN (zeta b) = 1) ->
  (forall phi:DT, exists a:R,
    @is_submanifold_oriented_integral R h2 n m U hU B zeta phi a) ->
  forall K:set XT, compact K -> K `<=` U -> (H (B `&` K) < +oo)%E.
Proof.
move=> hUnit hTests K hK hKU.
pose Kc := @Build_smooth_compact_set R X NX hNX U K hKU hK.
have [gamma [W [_ [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 n U hU Kc.
pose form (i:I) := @current_constant_form R h2 n U hU m (omega i).
pose phi (i:I) : DT := @current_scalar_cutoff_form_test R h2 n m U hU (form i) gamma.
pose f (i:I) (b:BT) := pairing (zeta b) (Tval (phi i) (set_val b)).
pose g (i:I) (b:BT) := EN (e i) * `|f i b|.
have hH := @hausdorff_measure_is_measure R XT m.
have hTau := @open_subspace_measure_is_measure R XT B H hH.
have hSumm i : summable_real_functions tau (f i).
  exact: (hTests (phi i)).
have hGsum i : summable_real_functions tau (g i).
  exact: (@summable_real_scale R BT tau hTau (fun b=>`|f i b|) (EN (e i))
    (@summable_real_absolute R BT tau hTau (f i) (hSumm i))).
pose F (b:BT) := \sum_(i:I) g i b.
have hF : summable_real_functions tau F.
  have hZero : summable_real_functions tau (fun _=>0%R).
    exists 0; exact: real_total_zero_integral hTau.
  have hh := @function_lattice_sequence_sum R BT I (summable_real_functions tau)
    (@summable_real_functions_lattice R BT tau hTau) (enum I) g hZero (fun i _ => hGsum i).
  have hE : (fun b:BT => \sum_(i <- enum I) g i b) = F.
    apply: funext => b; by rewrite /F -big_enum.
  by rewrite hE in hh.
have [a ha] := hF.
have hPos b : 0 <= F b.
  apply: sumr_ge0 => i _.
  exact: mulr_ge0 (@exterior_norm_nonnegative R h2 X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m (e i)) (normr_ge0 _).
pose S : set BT := set_val @^-1` K.
have hOn b : S b -> 1 <= F b.
  move=> hb.
  have hUb := hKU (set_val b) hb.
  have hSame i : Tval (phi i) (set_val b) = omega i.
    rewrite /phi (@current_scalar_cutoff_form_test_values R h2 n m U hU (form i) gamma (set_val b) hUb)
      (hOne _ (hKW _ hb)) zero_formK scale1r /form.
    exact: (@current_constant_form_values R h2 n U hU m (omega i) (set_val b) hUb).
  rewrite -(hUnit b); apply: le_trans (oriented_vector_coordinate_bound (zeta b)) _.
  apply: ler_sum => i _; by rewrite /g /f (hSame i).
have hKm : measure_measurable H K.
  apply: (borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R XT m)).
  apply: closed_borel_set; exact: (compact_closed (@metric_hausdorff R XT) hK).
have hSm := @open_subspace_preimage_measurable R XT B H K hKm.
have hEst := @real_total_integral_level_lower_bound R BT tau hTau S F a%:E 1 hSm
  (@ltr01 R) ha hPos hOn.
have hImage : set_val @` S = B `&` K.
  apply/seteqP; split.
  - move=> _ [b hb <-]; split; first exact: set_valP b; exact hb.
  - move=> x [hb hx]; exists (@exist XT (fun z=>z \in (B:set XT)) x (mem_set hb)); by [].
change (is_true ((1 * H (set_val @` S) <= a%:E)%E)) in hEst.
rewrite mul1e hImage in hEst; exact: le_lt_trans hEst (ltry _).
Qed.

(** Source for [oriented_hausdorff_action_requires_local_finiteness]:
    the full test action in the displayed formula of 4.1.31(1),
    p. 389, implies the compact-local Hausdorff bound appearing in its
    hypotheses. Each cutoff coordinate pairing has a finite integral,
    so its absolute value does as well by 2.4.4(8), p. 82. *)
Theorem oriented_hausdorff_action_requires_local_finiteness
    (T:@current_space R h2 n U hU m) :
  (forall b:BT, EN (zeta b) = 1) ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta T ->
  forall K:set XT, compact K -> K `<=` U -> (H (B `&` K) < +oo)%E.
Proof.
move=> hUnit hT.
have hTests (phi : DT) : exists a : R,
    @is_submanifold_oriented_integral R h2 n m U hU B zeta phi a.
  exists (@current_value R h2 n U hU m T phi).
  exact: hT phi.
exact: (oriented_hausdorff_test_integrals_require_local_finiteness hUnit hTests).
Qed.
End Necessity.
