(** Federer (1969), 4.1.29, p. 387, first paragraph.
    Federer states that the metric space F_(m,K)(U) is separable
    when K is a compact Lipschitz neighbourhood retract in U.
    Of the three references he gives, we use the L1 pair
    representation of 4.1.18. The retraction sends a single
    countable family of pairs to a dense set for the original
    flat norm F_K. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import NormBoundedLinearTopology
  Hom Bilinear ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant SmoothCompactSet
  CurrentSpaces FlatCurrentsUP FlatCurrentSpaces LinearSubspaceRepresentationUP
  CurrentFlatNorm CurrentLonePairImageUP CurrentLonePairImageSealed
  CurrentLonePairCost CurrentLonePairGlobalFlat CurrentLonePairCountableDensity
  CurrentLipschitzFlatCoefficient CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentLonePairLipschitzRangeBound
  CurrentLonePairRetractionOnto LipschitzNeighbourhoodRetractUP
  LipschitzNeighbourhoodRetractBasic CompactLocalLipschitzRetract
  SeminormControlledOntoSeparable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FixedCompactFlatSeparability.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation F := (@flat_current_space R h2 n m U hU K).
Local Notation inc := (@flat_current_inclusion R h2 n m U hU K).
Local Notation hF := (@flat_current_space_laws R h2 n m U hU K).
Local Notation N := (@flat_current_norm R h2 n m U hU K).
Local Notation hN := (@flat_current_norm_is_norm R h2 n m U hU K).
Local Notation FT := (real_norm_metric_space hN).

(** Source for [flat_current_local_neighbourhood_retract_separable]:
    the separability assertion in 4.1.29, p. 387, extends to a
    compact local Lipschitz neighbourhood retract by shrinking
    the retraction domain. The proof covers every natural current
    degree. The space is the actual opaque F_(m,K)(U), equipped
    with its inherited original F_K norm. Empty K and U and
    the zero ambient or coefficient dimensions remain included. *)
Theorem flat_current_local_neighbourhood_retract_separable
    (hRetract : @is_metric_local_lipschitz_neighbourhood_retract R XT
      U (smooth_compact_carrier K)) :
  exists D : set FT, countable D /\ dense D.
Proof.
have hGlobal := @compact_local_lipschitz_retract_is_lipschitz_retract R n U hU K hRetract.
have [W [r [hGeometry hLip]]] := hGlobal.
have hKW : smooth_compact_carrier K `<=` W :=
  @metric_neighbourhood_retraction_contains R XT U
    (smooth_compact_carrier K) W r hGeometry.
have hWU : W `<=` U := @metric_neighbourhood_retraction_in_ambient R XT
  U (smooth_compact_carrier K) W r hGeometry.
have hOpenU : @open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have hOpenW : @open XT W.
  have [O [hO ->]] := @metric_neighbourhood_retraction_relative_open R XT
    U (smooth_compact_carrier K) W r hGeometry.
  exact: openI hOpenU hO.
have hW : forall x, W x -> norm_domain_interior NX W x.
  move=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).2
    (open_nbhs_nbhs (conj hOpenW hx)).
have hRange : forall x, W x -> smooth_compact_carrier K (r x) :=
  @metric_neighbourhood_retraction_range R XT U
    (smooth_compact_carrier K) W r hGeometry.
have hImage : forall x, W x -> U (r x).
  move=> x hx; exact: (smooth_compact_in_domain K (r x) (@hRange x hx)).
have hFixed : forall x, smooth_compact_carrier K x -> r x=x :=
  @metric_neighbourhood_retraction_fixed R XT U
    (smooth_compact_carrier K) W r hGeometry.
pose P := @current_lone_pair_space R h2 n m W hW.
pose q := @CurrentLonePair.map R h2 n m W hW.
pose J := @current_lone_pair_cost R h2 n m W hW.
pose hFlat := @current_lone_pair_is_flat R h2 n m W hW.
pose hLocal := @metric_lipschitz_is_local R XT XT W r hLip.
pose Push := fun v : P => @CurrentFlatLipschitzPushforward.value R h2 n n m
  W U hW hU r hImage hLocal (q v) (hFlat v).
pose L := @metric_lipschitz_constant R XT XT W r hLip.
pose c := current_lipschitz_flat_coefficient m L.
have hC : 0<=c.
  exact: (@current_lipschitz_flat_coefficient_nonnegative R m L
    (@metric_lipschitz_constant_nonnegative R XT XT W r hLip)).
have hBound v := @current_lone_pair_lipschitz_range_bound R h2 n m
  W U hW hU r hImage hLip K hRange v.
have hPickExists (v : P) : exists z : F, inc z=Push v.
  exact: (subspace_representation_full hF (hBound v).1).
pose pick (v : P) : F := projT1 (cid (hPickExists v)).
have hPick v := projT2 (cid (hPickExists v)).
have hOnto : forall z : FT, exists v : P, pick v=z.
  move=> z.
  have [v hValue] := @current_lone_pair_retraction_onto R h2 n m U W
    hU hW hWU K hKW r hImage hLip hFixed (inc z)
    (subspace_representation_member hF z).
  exists v; apply: (subspace_representation_injective hF).
  exact: (eq_trans (hPick v) hValue).
have hControl : forall v w : P, @mdist R FT (pick v) (pick w)<=c*J (v-w).
  move=> v w.
  have hDifferenceValue : q (v-w)=q v-q w := Bilinear.linB (hom_linear q) v w.
  have hDifference : @is_flat_current R h2 n m W hW (q v-q w).
    rewrite -hDifferenceValue; exact: (hFlat (v-w)).
  have hSame := @current_flat_lipschitz_pushforward_congruence R h2 n n m
    W U hW hU r hImage hLocal (q (v-w)) (q v-q w)
    (hFlat (v-w)) hDifference hDifferenceValue.
  have hSubtract := @current_flat_lipschitz_pushforward_subtract R h2 n n m
    W U hW hU r hImage hLocal (q v) (q w) (hFlat v) (hFlat w) hDifference.
  have hPushDifference : Push (v-w)=Push v-Push w := eq_trans hSame hSubtract.
  have hInclusionDifference : inc (pick v-pick w)=Push (v-w).
    rewrite (Bilinear.linB (hom_linear inc)) (hPick v) (hPick w).
    exact: esym hPushDifference.
  have hEstimate : (@current_flat_norm R h2 n m U hU K (Push (v-w)%R)<=
      (c * J (v-w)%R)%R%:E)%E := (hBound (v-w)).2.
  rewrite -hInclusionDifference (@flat_current_norm_value R h2 n m U hU K
    (pick v-pick w)) lee_fin in hEstimate.
  rewrite real_norm_metric_distanceE; exact: hEstimate.
have [A [hCountable hApprox]] := @current_lone_pair_countable_density R h2 n m W hW.
exact: (@seminorm_controlled_onto_separable R P J FT pick c hC A
  hCountable hApprox hOnto hControl).
Qed.

(** Source for [flat_current_neighbourhood_retract_separable]:
    the compact Lipschitz neighbourhood retract case stated
    by Federer in 4.1.29, p. 387, first paragraph. *)
Corollary flat_current_neighbourhood_retract_separable
    (hRetract : @is_metric_lipschitz_neighbourhood_retract R XT
      U (smooth_compact_carrier K)) :
  exists D : set FT, countable D /\ dense D.
Proof.
apply: flat_current_local_neighbourhood_retract_separable.
exact: (@metric_lipschitz_neighbourhood_retract_local R XT U
  (smooth_compact_carrier K) hRetract).
Qed.
End FixedCompactFlatSeparability.
