(** Federer (1969), 5.2.3, p. 536: Cauchy's inequality
    estimates the three source terms in the cutoff calculation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear LinearBasis GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerMetric InnerNorm
  HilbertFormCompactness NormMetric HomSpaceNormTopology FiniteCoordinates
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP MeasureRestriction
  MeasureRestrictionSupport MeasureAlmostUP MeasurableFunctionUP
  MeasureIntegralUniqueness PartialFunctionUP PartialFunctionBasic PartialSmoothingConvolutionUP
  EllipticL2 EllipticL2PairingBound EllipticWeakSourceSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakCutoffSourceBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation TY := (inner_metric_space hY).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation J := (@euclidean_inner_product R k).
Variable U : set X.
Local Notation S := [set x : T | U x].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation nu := (measure_restrict mu S).
Local Notation D := (@current_map_differential R m k U).
Variable (Omega : partial_function T TH) (chi : partial_function T TY).
Variable f : X -> Y.
Variable phi : X -> R.
Variable P : X -> H.
Local Notation F := (fun x => phi x *: f x).
Local Notation G := (fun x => phi x ^+ 2 *: f x).
Local Notation wO := (@partial_scalar_vector_weight R T H (inner_norm hH) (inner_norm_real_norm hH) phi Omega).
Local Notation wC := (@partial_scalar_vector_weight R T Y (inner_norm hY) (inner_norm_real_norm hY) phi chi).
Local Notation totalH := (fun g : X -> H => partial_function_total (fun x : T => (g x : TH))).
Local Notation totalY := (fun g : X -> Y => partial_function_total (fun x : T => (g x : TY))).

(** Source for [elliptic_weak_cutoff_source_bound]: the
    Cauchy bounds for the last three terms of the inequality
    on p. 536 in Federer 5.2.3. *)
Theorem elliptic_weak_cutoff_source_bound (p a s om ch u v : R) :
  is_measure_measurable_function nu Omega -> is_measure_measurable_function nu chi ->
  @is_measure_measurable_function R T TH nu wO -> @elliptic_l2_norm R T nu H Q hH wO = om%:E ->
  @is_measure_measurable_function R T TY nu wC -> @elliptic_l2_norm R T nu Y J hY wC = ch%:E ->
  is_measure_measurable_function nu (totalH P) -> elliptic_l2_norm nu (totalH P) = p%:E ->
  is_measure_measurable_function nu (totalH (D F)) -> elliptic_l2_norm nu (totalH (D F)) = a%:E ->
  is_measure_measurable_function nu (totalY F) -> elliptic_l2_norm nu (totalY F) = s%:E ->
  (forall x, U x -> D F x = P x + phi x *: D f x /\
    D G x = (2 * phi x) *: P x + phi x ^+ 2 *: D f x) ->
  elliptic_l2_pairing nu Q Omega (totalH (D G)) u%:E ->
  elliptic_l2_pairing nu J chi (totalY G) v%:E ->
  u + v <= om * p + om * a + ch * s.
Proof.
move=> hOm hChi hOmW hOmVal hChiW hChiVal hP hPVal hDF hDFVal hF hFVal hDiff hU hV.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
have hOmN := elliptic_inner_norm_measurable hn hOm.
have hChiN := elliptic_inner_norm_measurable hn hChi.
have hSu : measure_almost_everywhere nu S :=
  @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx => hx).
have [q [basis hBasis]] := @hom_space_finite_basis R X Y m
  (@coordinate_basis R m) (@coordinate_basisP R m)
  k (@coordinate_basis R k) (@coordinate_basisP R k).
have [i [hi hI]] := @elliptic_l2_pairing_bound R T H Q hH q basis hBasis
  nu hn wO (totalH P) om p hOmW hP hOmVal hPVal.
have [j [hj hJ]] := @elliptic_l2_pairing_bound R T H Q hH q basis hBasis
  nu hn wO (totalH (D F)) om a hOmW hDF hOmVal hDFVal.
have [l [hl hL]] := @elliptic_l2_pairing_bound R T Y J hY k
  (@coordinate_basis R k) (@coordinate_basisP R k) nu hn wC (totalY F)
  ch s hChiW hF hChiVal hFVal.
have hG x : S x -> D G x = phi x *: (P x + D F x).
  move=> hx; have [hOne hTwo] := hDiff x hx.
  rewrite hOne hTwo !scalerDr scalerA addrA -scalerDl.
  have hScale : phi x+phi x = 2*phi x by ring.
  by rewrite hScale expr2.
have hUSplit := @elliptic_weak_gradient_pairing_split R T H (inner_norm hH)
  (inner_norm_real_norm hH) Q (inner_bilinear hH) nu hn S hSu Omega hOmN phi
  (D G) P (D F) i j hG hi hj.
have hG' x : S x -> G x = phi x *: F x.
  by move=> _; rewrite scalerA expr2.
have hVSplit := @elliptic_weak_source_pairing_transfer R T Y (inner_norm hY)
  (inner_norm_real_norm hY) J (inner_bilinear hY) nu hn S hSu chi hChiN phi
  F G l hG' hl.
have hUE : u = i+j := EFin_inj (measure_integral_unique hU hUSplit).
have hVE : v = l := EFin_inj (measure_integral_unique hV hVSplit).
rewrite hUE hVE.
exact: lerD (lerD (le_trans (ler_norm i) hI) (le_trans (ler_norm j) hJ))
  (le_trans (ler_norm l) hL).
Qed.
End WeakCutoffSourceBound.
