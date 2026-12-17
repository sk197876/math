(** Federer (1969), 4.3.13, pp. 451–452: slicing a compact
    flat current by a locally Lipschitz map into an oriented
    class-one manifold, with the original pairing identity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormOpenPreimage OpenLocalLipschitzCompact InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  CurrentCoefficientNorms CurrentMeasurableProductCoefficients CurrentSpaces CurrentPointEvaluation
  CurrentContraction CurrentDensityAction CurrentDensityArithmetic FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed SmoothTestSpaces MapSliceImage LipschitzUP
  EuclideanSubmanifoldUP SubmanifoldOrientationUP HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic BaireFunctions RealMetricBackground SliceManifoldVolumeForm SliceManifoldBorel
  SliceManifoldCharts SliceManifoldLocalisation SliceManifoldChartSlice
  SliceManifoldImageSum SliceManifoldPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldTarget.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N D j k : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R D).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R D)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation ZI := (inner_metric_space (@euclidean_inner_productP R D)).
Local Notation FullZ := (fun _ : Z => True).
Local Notation hFullZ := (fun (z : Z) (_ : True) => norm_full_domain_interior NZ z).
Local Notation H := (@hausdorff_measure R ZI n).
Local Notation hH := (@hausdorff_measure_is_measure R ZI n).
Local Notation V := (exterior_power Z n).
Local Notation A := (A_m Z R^o n).
Local Notation M := (@current_vector_mass R h2 D n).
Local Notation hM := (@current_vector_mass_real_norm R h2 D n).
Local Notation VM := (real_norm_metric_space hM).
Local Notation RM := (real_line_metric R).
Variable B : set Z.
Local Notation BT := [the topologicalType of set_type (B : set ZT)].
Variable P : BT -> VM.
Hypothesis hB : @is_euclidean_submanifold R D n 1 B.
Hypothesis hP : @is_submanifold_orienting_field R h2 D n B P.
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Z.
Hypothesis hf : @is_locally_metric_lipschitz R XT ZT U f.
Hypothesis hfB : forall x, U x -> B (f x).
Arguments hfB : clear implicits.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation Flat := (@is_flat_current R h2 N (k+n) U hU).
Local Notation supp := (@current_support R h2 N U hU (k+n)).
Local Notation CT := (@current_test_space R h2 N U hU k).
Local Notation eval := (@current_value R h2 N U hU k).
Local Notation Chart := (@slice_manifold_chart R h2 D n B P).
Local Notation S c T hT := (@slice_manifold_chart_slice R h2 N D j k B P c U hU f hf T hT).
Local Notation contract psi := (@current_contraction R h2 N k n U hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU k) psi)).
Local Notation hContract T psi hT := (@map_slice_contraction_flat R h2 N n k U hU T psi hT).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 N D n U FullZ hU hFullZ f (fun _ _ => Logic.I) hf).
Local Notation sign := ((-1 : R)^+(n*k)).
Local Notation wt theta := (@slice_manifold_extend ZT RM B theta 0).

(** Source for [is_slice_manifold_coordinate_assembly]: use the
    chart construction of Federer 4.3.13, p. 452, via a finite
    smooth localisation on the compact input support (4.1.1,
    p. 345, and 4.1.12, p. 368). The derived slice is ambient
    zero-extended, and the orientations are those of P. *)
Definition is_slice_manifold_coordinate_assembly (T : C (k+n)) (sigma : Z -> C k) : Prop :=
  exists (J : choiceType) (I : {fset J}) (c : I -> Chart) (Ti : I -> C (k+n)) (hi : forall i, Flat (Ti i)),
    [ /\ T = \sum_(i : I) Ti i,
      (forall i x, supp (Ti i) x -> slice_manifold_chart_neighbourhood (c i) (f x)) &
      forall z, sigma z = \sum_(i : I) S (c i) (Ti i) (hi i) z ].

(** Source for [is_slice_manifold_pullback_evaluation]: the manifold
    form in the right side of Federer 4.3.13, p. 451. As in 4.3.1,
    p. 435, evaluate the actual pushforward of T restricted psi
    against the target form, with the sign from reversing the two
    contraction degrees. *)
Definition is_slice_manifold_pullback_evaluation (w : Z -> V) (theta : BT -> RM)
    (Omega : Z -> A) (a : R) : Prop :=
  is_measure_integral H (real_total_integrand (fun z => pairing (w z) (wt theta z *: Omega z))) (sign*a)%:E.

(** Source for [federer_4_3_13]: Federer 4.3.13, pp. 451–452,
    the coordinate definition and its stated analogue of 4.3.2(1).
    The form Omega is assumed continuous on an open neighbourhood
    of B and has unit pairing against P there on B. The integral is
    exactly over H^n restricted to B, and the density represents
    the actual pushforward f#(T restricted psi). *)
Theorem federer_4_3_13 (T : C (k+n)) (hT : Flat T) :
  exists sigma : Z -> C k, is_slice_manifold_coordinate_assembly T sigma /\
    (forall z, ~ B z -> sigma z = 0) /\
    forall psi : CT, exists w : Z -> V,
      [ /\ @is_current_density_action R h2 D n H w (Push (contract psi T) (hContract T psi hT)),
        is_measure_measurable_function H (partial_function_total (fun z : ZT => (w z : VM))),
        is_measure_summable H (real_total_integrand (fun z => M (w z))) &
        forall (theta : BT -> RM) (Omega : Z -> A) (W : set ZT),
          is_baire_function theta -> (exists c : R, 0 <= c /\ forall b, `|theta b| <= c) ->
          open W -> B `<=` W -> continuous (fun z : set_type W => (Omega (set_val z) :
            real_norm_metric_space (@current_form_comass_real_norm R h2 D n))) ->
          (forall b : BT, pairing (P b) (Omega (set_val b)) = 1) ->
          exists a : R,
            is_measure_subset_integral H B (real_total_integrand (fun z => wt theta z * eval (sigma z) psi)) a%:E /\
            is_slice_manifold_pullback_evaluation w theta Omega a ].
Proof.
pose patch (c : Chart) : set XT := [set x | U x /\ slice_manifold_chart_neighbourhood c (f x)].
pose atlas : set (set XT) := [set W | exists c : Chart, W = patch c].
have hPatchOpen c : @open XT (patch c).
  exact: (@norm_class_zero_open_preimage R X Z NX NZ hNX hNZ U (slice_manifold_chart_neighbourhood c) f
    (@norm_open_local_lipschitz_class_zero R X Z NX NZ hNX hNZ U f hU hf)
    (@slice_manifold_chart_neighbourhood_open R h2 D n B P c)).
have hAtlas : (\bigcup_(W in atlas) W) = U.
  apply/seteqP; split=> x.
  - by move=> [W [c ->] [hx _]].
  - move=> hx.
    have [c hc] := @slice_manifold_chart_exists R h2 D n B P hB hP (f x) (hfB x hx).
    by exists (patch c); [exists c|split].
have hAtlasOpen W : atlas W -> @open XT W.
  by move=> [c ->]; exact: hPatchOpen.
have [J [I [W [Ti [hTi hLocal]]]]] := @slice_manifold_flat_partition R h2 N (k+n) U hU atlas T
  hAtlasOpen hAtlas hT.
have hChoose (i : I) : exists c : Chart, W i = patch c := (hLocal i).1.
have [c hc] := choice hChoose.
pose hi i := (hLocal i).2.1.
have hSupp i x : supp (Ti i) x -> slice_manifold_chart_neighbourhood (c i) (f x).
  move=> hx; have h := (hLocal i).2.2 x hx.
  have hw := h.2; by rewrite (hc i) in hw; exact: hw.2.
pose sigma z := \sum_(i : I) S (c i) (Ti i) (hi i) z.
exists sigma; split.
  by exists J, I, c, Ti, hi; split.
split.
  move=> z hz; apply: big1=> i _.
  rewrite /slice_manifold_chart_slice; case: pselect=> h; last reflexivity.
  exfalso; exact: hz h.1.
move=> psi.
pose Q i := Push (contract psi (Ti i)) (hContract (Ti i) psi (hi i)).
have hCharts (i : I) := @slice_manifold_chart_slice_density R h2 N D j k B P (c i)
  U hU f hf (Ti i) (hi i) hfB (hSupp i) psi.
have [v hv] := choice hCharts.
pose w z := \sum_(i : I) v i z.
have hSource : contract psi T = \sum_(i : I) contract psi (Ti i) by rewrite hTi linear_sum.
have hImage := @slice_manifold_pushforward_sum R h2 N D n U hU f hf _ (fun i : I => contract psi (Ti i))
  (fun i => hContract (Ti i) psi (hi i)) (contract psi T) (hContract T psi hT) hSource.
have hA : @is_current_density_action R h2 D n H w (\sum_(i : I) Q i).
  apply: (@current_density_finite_sum_action R h2 D n H hH _ v Q)=> i.
  by case: (hv i).
have [hWm hWs] := @slice_manifold_summable_field_sum R ZT V M hM H hH
  (@current_vector_coefficient_separable R h2 D n) _ v
  (fun i => ltac:(by case: (hv i))) (fun i => ltac:(by case: (hv i))).
exists w; split=> //.
- by rewrite hImage.
- move=> theta Omega W0 hTheta hBound _ _ _ hOmega.
  have hCoeff : measure_almost_everywhere H [set z |
      forall b : BT, set_val b = z -> w z = (sign * eval (sigma z) psi) *: P b].
    have hAll := measure_almost_everywhere_countable hH (countableP (@setT I))
      (fun i _ => ltac:(have [_ _ _ h] := hv i; exact: h)).
    apply: (measure_almost_everywhere_mono hH _ hAll)=> z hz b hb.
    rewrite /w /sigma current_value_finite_sum big_distrr scaler_suml.
    apply: eq_bigr=> i _.
    exact: (hz i Logic.I).2 b hb.
  have hSign : sign * sign = 1 by rewrite -expr2 sqrr_sign.
  exact: (@slice_manifold_pairing_integral R h2 D j B P hB hP theta Omega hOmega
    w (fun z => eval (sigma z) psi) sign hTheta hBound hWm hWs hSign hCoeff).
Qed.
End SliceManifoldTarget.
