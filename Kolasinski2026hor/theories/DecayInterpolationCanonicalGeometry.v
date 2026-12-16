(** Kolasiński, Lemmas 9.15, 9.20 and 9.22. Apply the sheet
    decomposition to the ambient cut of the same local varifold
    and use the measured complement of the coincidence set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  EuclideanRectangularAdjoint CoveringFamilyUP MetricClosedBalls MetricSubsetBackground MetricDensities
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction RadonBorelRegularity CountingMeasure NonnegativeSum PartialFunctionUP LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardRectifiableVarifolds AllardSetVarifold AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting Section8GradientL2 HeightCylinderGeometry DecayCoincidence
  DecayDefectLocalCut DecaySheetAtScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayInterpolationCanonicalGeometry.
Variables (R : realType) (m l Q : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (U K : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (A : set (X n)) (r s eps Lambda : R) (g : X m -> X l).
Local Notation Vc := (@allard_local_base_cut R n m U V K).
Local Notation mu := (local_varifold_weight V).
Local Notation nu := (varifold_weight Vc).
Local Notation X0 := (@mk2_8_2_X R m l mu p A Q).
Local Notation f := (@menne_3_15_f R m l mu p q A Q).
Local Notation Y := (X0 `&` [set x : X m | f x=menne_repeated_point Q (g x)]).
Local Notation C := (@metric_closed_ball R (X m) 0 s).
Local Notation cylinder rho := (@mk2_closed_cylinder R n m T (0:X n) rho r).
Local Notation stratum := [set z : X n | partial_function_graph (metric_density m mu) z (Q%:R:R)%:E].
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).

Theorem mk2_9_22_geometry_of_canonical_approximation :
  0 < r -> 0 <= Lambda -> (0 < Q)%N -> mk2_8_2_projections T p q ->
  is_rectifiable_varifold Vc -> A `<=` interior K -> A `<=` menne_cylinder T (0:X n) r r%:E ->
  mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g ->
  (mu K < +oo)%E -> cylinder s `<=` interior K -> measure_measurable Leb X0 -> is_metric_lipschitz_bound X0 f Lambda ->
  (Leb (C `\` X0) <= ((6:R)^+m*eps*s^+m)%:E)%E -> (mu (cylinder s `\` stratum) <= (eps*s^+m)%:E)%E ->
  (Leb (C `\` Y) <= (((6:R)^+m+1)*eps*s^+m)%:E)%E /\
  exists (B D : J -> set (X m)) (u : J -> X m -> X l),
    let F a := (fun x : X m => (j x+i (u a x):X n)) @` D a in
    let W S := nonnegative_sum setT (fun a => @set_varifold R n m (F a) S) in
    (forall a, measure_measurable Leb (B a) /\ D a `<=` B a /\ Leb (B a `\` D a)=0%E /\
      metric_set_bounded (D a) /\ measure_measurable Leb (D a)) /\
    (forall a, is_metric_lipschitz_bound setT (u a) Lambda) /\
    (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) /\
    (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x=y] = (menne_multiplicity (f x) y)%:R%:E) /\
    forall S, (W S <= Vc S)%E.
Proof.
move=> r0 Lambda0 Q0 frame rect_V A_K A_cyl fits barycentre finite small_K measured lip holes low.
have [volume_nu radon_nu] := allard_3_1 rect_V.1.
have regular := radon_borel_regular volume_nu radon_nu.
have finite_nu : (nu setT < +oo)%E by rewrite allard_local_base_cut_weight setTI.
have contained : A `<=` cylinder r.
  have equal : menne_cylinder T (0:X n) r r%:E=cylinder r.
    apply/seteqP; split=> z; rewrite /menne_cylinder /mk2_closed_cylinder /mkset lee_fin
      (linB (hom_eval_linear _)) hom_of_linearE; by [].
  by rewrite -equal.
have agree S : S `<=` interior K -> mu S=nu S.
  move=> Si; rewrite (@allard_local_base_cut_weight R n m U V K S).
  have inside : S `<=` K := subset_trans Si (@interior_subset (X n) K).
  by rewrite (setIidl inside).
have [same_X same_req] := @mk2_9_19_good_base_weight_agreement R m l Q (interior K) A mu nu p q f
  (@open_interior (X n) K) A_K agree.
have same_f := @mk2_9_19_canonical_fibre_weight_agreement R m l Q (interior K) A mu nu p q
  (@open_interior (X n) K) A_K agree.
have bary_nu : mk2_8_2_g_requirement (@mk2_8_2_X R m l nu p A Q) f g by rewrite -same_X.
have holes_nu : (Leb (C `\` @mk2_8_2_X R m l nu p A Q) <= ((6:R)^+m*eps*s^+m)%:E)%E by rewrite -same_X.
pose stratum_nu := [set z : X n | partial_function_graph (metric_density m nu) z (Q%:R:R)%:E].
have stratum_same : cylinder s `\` stratum_nu=cylinder s `\` stratum.
  have density := @mk2_9_19_carrier_densities_agree R m l (interior K) (cylinder s) mu nu
    (@open_interior (X n) K) small_K agree.
  apply/seteqP; split=> z [Cz missing]; split=> // hz; apply: missing.
  - exact: ((density z Cz).2 _).1 hz.
  exact: ((density z Cz).2 _).2 hz.
have low_nu : (nu (cylinder s `\` stratum_nu) <= (eps*s^+m)%:E)%E.
  rewrite stratum_same -(agree (cylinder s `\` stratum) (fun z hz => small_K z hz.1)).
  exact low.
split.
- have complement := @mk2_9_20_coincidence_complement R m l Q nu T p q A f g r s eps
    Q0 frame contained (same_req.1 fits) bary_nu volume_nu regular finite_nu holes_nu low_nu.
  by rewrite -same_X in complement.
have sheets := @mk2_9_15_varifold_of_canonical_sheets R m l Q Vc T p q A r Lambda r%:E r0 Lambda0 Q0 frame rect_V A_cyl.
rewrite -same_X -same_f in sheets.
have [B [D [u [domains [_ [extensions [charts [counts [_ [ordered _]]]]]]]]]] := sheets (same_req.1 fits) measured lip.
exists B,D,u; split=> //.
- move=> a.
  have [DB [null [bounded_D meas_D]]] := domains a.
  have union : D a `|` (B a `\` D a)=B a.
    apply/seteqP; split=> x; first by case=> [Dx|[Bx _]]; [exact: DB x Dx|exact Bx].
    move=> Bx; case: (pselect (D a x))=> Dx; [by left|by right].
  split; last exact: domains a.
  rewrite -union; exact: (measure_measurable_union LM meas_D (measure_null_measurable LM null)).
split=> //; split=> //; split=> // S.
apply: le_trans (ordered S) _.
rewrite /measure_restrict.
apply: (@measure_mono R GB Vc (varifold_measure rect_V.1) _ S).
by move=> z [_ Sz].
Qed.

End DecayInterpolationCanonicalGeometry.
