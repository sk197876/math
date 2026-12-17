(** Federer (1969), 4.3.6, p. 443: integrate the costs of a
    rectifiable decomposition of the slice, and then take
    the infimum of the source costs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed CurrentMassBasic
  CurrentSliceFlatLength FlatCurrentsUP LipschitzUP LipschitzConstant
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralFlatSizeSealed
  IntegralFlatSizeUP RectifiableCurrentApproximationUP RectifiableCurrentBasic
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderTopology ExtendedRealPartial PartialExtendedArithmetic
  PartialExtendedOrderLoci PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialZeroExtension PartialZeroExtensionLaws MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral
  MeasureUpperIntegralMonotone MeasureUpperIntegralSubadditive
  MapSliceDefinition MapSliceImage SlicePropertiesMass SliceIntegralFlatPairs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralFlatSize.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U f.
Variable K : smooth_compact_set hNX U.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Local Notation Flat d := (@is_flat_current R h2 N d U hU).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation IFlat d := (@is_integral_flat_current_supported_in R h2 N U hU d K).
Local Notation bd d := (@current_boundary R h2 N d U hU).
Local Notation Slice d T hT y := (@map_slice R h2 N n d U hU f hLocal T hT y).
Local Notation At d T hT y Z := (@is_map_slice_at R h2 N n d U hU f hLocal T hT y Z).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation S d T hT := (@IntegralFlatSize.value R h2 N d U hU K T hT).
Local Notation UB G := (measure_upper_integral Leb (partial_function_total G)).

(** Source for [slice_integral_flat_slice_size]: the integral flat
    gauge in Federer 4.3.6, p. 443, is the infimum of the rectifiable
    decomposition costs in 4.1.24, p. 382. Extend the integrand by zero
    outside the domain where the slice is integral flat in K. *)
Definition slice_integral_flat_slice_size (T : C (k + n)) (hT : Flat (k + n) T)
    (y : Y) : extended_real_line R :=
  if pselect (IFlat k (Slice k T hT y)) is left hs
    then (S k (Slice k T hT y) hs)%:E else 0%E.

Hypothesis hLower : forall (A : C (k + n)) (hA : Flat (k + n) A),
  Rect (k + n) A -> measure_almost_everywhere Leb [set y |
    At k A hA y (Slice k A hA y) /\ Rect k (Slice k A hA y)].
Hypothesis hHigher : forall (B : C (k.+1 + n)) (hB : Flat (k.+1 + n) B),
  Rect (k.+1 + n) B -> measure_almost_everywhere Leb [set y |
    At k.+1 B hB y (Slice k.+1 B hB y) /\ Rect k.+1 (Slice k.+1 B hB y)].

(** Source for [slice_integral_flat_rectifiable_mass_bound]: the
    bound of Federer 4.3.2(2), pp. 438–439, with weight one,
    applied to a rectifiable term of the decomposition in 4.3.6. *)
Local Lemma slice_integral_flat_rectifiable_mass_bound d (A : C (d + n))
    (hA : Rect (d + n) A) (hAf : Flat (d + n) A) :
  (UB (fun y : YT => M d (Slice d A hAf y)) <= (L ^+ n)%:E * M (d+n) A)%E.
Proof.
have h := @slice_mass_upper_integral R h2 N n d U hU f hLocal K L hLeast
  A (rectifiable_current_flat_supported hA) (rectifiable_current_finite_mass hA) hAf.
rewrite /measure_subset_upper_integral in h.
have he : partial_function_zero_extension (0 : extended_real_line R) setT
    (partial_function_total (fun y : YT => M d (Slice d A hAf y))) =
    partial_function_total (fun y : YT => M d (Slice d A hAf y)).
  apply: partial_function_graph_extensionality=> y a.
  exact: partial_zero_extension_whole_graph.
by rewrite he in h.
Qed.

(** Source for [slice_integral_flat_upper_of_pair]: bound the upper
    integral in Federer 4.3.6, p. 443, for one rectifiable decomposition.
    Integration uses monotonicity and subadditivity (2.4.3(2),(6),
    pp. 81–82) and 4.3.2(2), pp. 438–439. *)
Local Lemma slice_integral_flat_upper_of_pair (T A : C (k + n))
    (B : C (k.+1 + n)) (hT : Flat (k + n) T) :
  Rect (k+n) A -> Rect (k.+1+n) B -> T = A + bd (k + n) B ->
  (UB (slice_integral_flat_slice_size hT) <=
    (L ^+ n)%:E * (M (k+n) A + M (k.+1+n) B))%E.
Proof.
move=> hA hB hEq.
pose hAf : Flat (k+n) A := ex_intro _ K (rectifiable_current_flat_supported hA).
pose hBf : Flat (k.+1+n) B := ex_intro _ K (rectifiable_current_flat_supported hB).
pose a (y : YT) := M k (Slice k A hAf y).
pose b (y : YT) := M k.+1 (Slice k.+1 B hBf y).
have hAub := @slice_integral_flat_rectifiable_mass_bound k A hA hAf.
have hBub := @slice_integral_flat_rectifiable_mass_bound k.+1 B hB hBf.
have hFin d (D : C d) : Rect d D -> ((L ^+ n)%:E * M d D < +oo)%E.
  move=> hD.
  have hDfin := rectifiable_current_finite_mass hD.
  have hE : M d D = (fine (M d D))%:E.
    by rewrite fineK // ge0_fin_numE //; exact: current_mass_nonnegative.
  by rewrite hE -EFinM ltry.
have haFin : (UB a < +oo)%E := le_lt_trans hAub (hFin _ _ hA).
have hbFin : (UB b < +oo)%E := le_lt_trans hBub (hFin _ _ hB).
have hAdd : extended_add (UB a) (UB b) = Some ((UB a + UB b)%E).
  by rewrite /extended_add ltpinfty_adde_def.
have hSub := @measure_upper_integral_subadditive R YT Leb hLeb
  (partial_function_total a) (partial_function_total b) _ hAdd (lte_add_pinfty haFin hbFin).
have hMono : (UB (slice_integral_flat_slice_size hT) <= measure_upper_integral Leb
    (partial_extended_function_add (partial_function_total a) (partial_function_total b)))%E.
  apply: (@measure_upper_integral_monotone R YT Leb hLeb).
  have hPair := @slice_integral_flat_pair_formula R h2 N n k U hU f hLocal K
    A T B hAf hT hBf hEq (@hLower A hAf hA) (@hHigher B hBf hB).
  apply: (measure_almost_everywhere_mono hLeb _ hPair)=> y [_ hAy hBy hE].
  exists (slice_integral_flat_slice_size hT y), ((a y + b y)%E); split; first by [].
  split.
    apply/partial_extended_function_add_graph; exists (a y), (b y).
    have ha0 : (0 <= a y)%E := current_mass_nonnegative _.
    have hb0 : (0 <= b y)%E := current_mass_nonnegative _.
    split; first by []; split; first by [].
    by rewrite /extended_add ge0_adde_def.
  have hCost p : M k.+1 ((-1) ^+ p *: Slice k.+1 B hBf y) = b y.
    elim: p=> [|p hp]; first by rewrite expr0 scale1r.
    by rewrite exprS -scalerA scaleN1r current_mass_negate hp.
  rewrite /slice_integral_flat_slice_size.
  case: pselect=> hs.
  - have hSize := @IntegralFlatSize.laws R h2 N k U hU K (Slice k T hT y) hs.
    rewrite -(hCost n).
    exact: (integral_flat_size_lower hSize hAy hBy hE).
  - exfalso; apply: hs.
    by exists (Slice k A hAf y), ((-1) ^+ n *: Slice k.+1 B hBf y).
apply: le_trans hMono _.
apply: le_trans hSub _.
rewrite (ge0_muleDr _ (current_mass_nonnegative _) (current_mass_nonnegative _)).
exact: leeD hAub hBub.
Qed.

(** Source for [slice_integral_flat_upper_bound]: the sharp integrated
    integral flat gauge bound of Federer 4.3.6, p. 443.
    Take arbitrarily close rectifiable costs from 4.1.24, p. 382. *)
Theorem slice_integral_flat_upper_bound (T : C (k + n)) (hT : Flat (k + n) T)
    (hI : IFlat (k + n) T) :
  (UB (slice_integral_flat_slice_size hT) <= (L ^+ n * S (k+n) T hI)%:E)%E.
Proof.
apply/lee_addgt0Pr=> e he.
have hL : 0 <= L ^+ n := exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hDen : 0 < L ^+ n + 1 by lra.
pose delta := e / (L ^+ n + 1).
have hDelta : 0 < delta := divr_gt0 he hDen.
have hSize := @IntegralFlatSize.laws R h2 N (k+n) U hU K T hI.
have [A [B [hA [hB [hEq hCost]]]]] := integral_flat_size_approximate hSize hDelta.
apply: le_trans (slice_integral_flat_upper_of_pair hT hA hB hEq) _.
have hL0 : (0 <= (L ^+ n)%:E)%E by rewrite lee_fin.
apply: le_trans (lee_wpmul2l hL0 (ltW hCost)) _.
rewrite -EFinM -EFinD lee_fin mulrDr lerD2l.
have hL' : L ^+ n <= L ^+ n + 1 by rewrite lerDl ler01.
apply: le_trans (ler_wpM2r (ltW hDelta) hL') _.
by rewrite /delta mulrC divfK // gt_eqF.
Qed.
End SliceIntegralFlatSize.
