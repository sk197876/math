(** Allard (1972), 4.11, p. 442, and proof of 6.4,
    pp. 458–459. A mass plus variation bound on an
    open set passes to a weak limit in an open domain.
    Use independent tests of the two terms. Each
    variation test is evaluated on a compact local cut. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  MetricSubsetBackground CompactSupportFunctionUP CompactOpenContentUP RadonPositiveCompactOpenContent
  MeasureUP MeasureBasic RadonMeasureUP MeasureFamilySupremum MeasureRestriction ExtendedRealBoundsUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariation AllardFirstVariationFunctional AllardExtendedLimits
  AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardLocalFirstVariation
  AllardLocalLimitStationary AllardLocalWeightRegularity AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessLocalOpenBounds.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation KL := (@compactly_supported_continuous_functions R L).
Local Notation mu W := (@local_varifold_weight R n k U W).
Local Notation eta W := (@allard_local_total_first_variation R n k U W).
Local Notation cut W C := (@allard_local_base_cut R n k U W C).
Local Notation dvi := (@simplified_first_variation_integrand R n k).

Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).

Theorem allard_6_4_local_open_bound (G : set X) (M : R) :
  open U -> open G -> (forall j, allard_local_varifold (V_ j)) -> allard_local_varifold V ->
  (forall phi, KL phi -> (fun j => radon_value (V_ j) phi) @ \oo --> radon_value V phi) ->
  (forall j, (mu (V_ j) G + eta (V_ j) G <= M%:E)%E) ->
  (mu V G + eta V G <= M%:E)%E.
Proof.
move=> open_U open_G is_V_ is_V weak bound.
pose A := inc @^-1` (pi @^-1` G).
have open_A : open A.
  apply: ((continuousP inc).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U))).
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G).
have locally_compact := @allard_local_bundle_locally_compact R n k U open_U.
have content W : allard_local_varifold W -> is_compact_open_content (@radon_value R L W) W.
  move=> [measure_W radon_W].
  apply: (@radon_positive_compact_open_content R L W measure_W radon_W _ locally_compact).
  by move=> f hf; exact: (@radon_value_integral R L W measure_W radon_W f hf.1).
have mass_sup := content V is_V A open_A.
have test_mass j f : is_compact_open_test_function A f ->
    ((radon_value (V_ j) f)%:E <= mu (V_ j) G)%E.
  move=> f_A; apply: (extended_real_supremum_upper (content (V_ j) (is_V_ j) A open_A)).
  by exists f.
have test_bound (C : set X) (f : L -> R) (g : E -> E) (Dg : E -> Hom E E) :
    compact C -> C `<=` U -> is_compact_open_test_function A f ->
    first_variation_admissible (interior C `&` G) g Dg ->
    radon_value V f + first_variation (cut V C) Dg <= M.
  move=> compact_C C_U f_A test_g.
  have on_C : first_variation_admissible (interior C) g Dg.
    have [is_g support_g bound_g] := test_g; split=> // x gx; exact: (support_g x gx).1.
  have [K_dvi off_C restricted_dvi] := @allard_local_test_integrand R n k U C g Dg compact_C C_U on_C.
  have comparison j : radon_value (V_ j) f + radon_value (V_ j) (dvi Dg \o inc) <= M.
    rewrite -(allard_local_cut_radon_value (is_V_ j) compact_C C_U K_dvi off_C).
    have b_le : ((first_variation (cut (V_ j) C) Dg)%:E <= eta (V_ j) G)%E.
      apply: le_trans _ (measure_mono (allard_local_total_first_variation_is_measure (is_V_ j))
        (fun x (hx : (interior C `&` G) x) => hx.2)).
      rewrite (allard_local_total_first_variationE (is_V_ j) compact_C C_U (@subIsetl _ _ _)).
      rewrite (total_first_variation_open (cut (V_ j) C) (openI (open_interior C) open_G)).
      apply: ereal_sup_ubound; by exists g, Dg.
    by move: (le_trans (leeD (test_mass j f f_A) b_le) (bound j)); rewrite -EFinD lee_fin.
  rewrite /first_variation (allard_local_cut_radon_value is_V compact_C C_U K_dvi off_C).
  have sum_limit : (fun j => (radon_value (V_ j) f + radon_value (V_ j) (dvi Dg \o inc) : R^o))
      @ \oo --> (radon_value V f + radon_value V (dvi Dg \o inc) : R^o).
    apply: (@cvgD R R^o); [exact: weak _ f_A.1 | exact: weak _ restricted_dvi].
  case: (lerP _ M)=> // too_large.
  have [j hj] := @filter_ex _ _ _ _ (real_cvg_eventually_gt sum_limit too_large).
  by move: hj; rewrite ltNge comparison.
have W_bound : (V A <= M%:E)%E.
  apply: (extended_real_supremum_least mass_sup)=> _ [f [f_A ->]].
  have zero := first_variation_admissible_zero (R:=R) (n:=n) (interior set0 `&` G).
  have empty_U := @sub0set X U.
  have h := test_bound set0 f _ _ compact0 empty_U f_A zero.
  by move: h; rewrite (first_variation_zero (allard_local_base_cut_varifold is_V compact0 empty_U)) addr0 -lee_fin.
have finite_mass : V A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative is_V.1 A)); exact: le_lt_trans W_bound (ltry _).
have bound_eta : (eta V G <= (M-fine (V A))%:E)%E.
  apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> _ [C [[compact_C C_U] ->]]; rewrite /measure_restrict.
  rewrite (total_first_variation_open (cut V C) (openI (open_interior C) open_G)).
  apply: ge_ereal_sup=> _ [g [Dg [test_g ->]]].
  have bound_mass : (V A <= (M-first_variation (cut V C) Dg)%:E)%E.
    apply: (extended_real_supremum_least mass_sup)=> _ [f [f_A ->]].
    have h := test_bound C f g Dg compact_C C_U f_A test_g.
    rewrite lee_fin; lra.
  move: bound_mass; rewrite -(fineK finite_mass) !lee_fin; lra.
change ((V A+eta V G <= M%:E)%E).
apply: le_trans (leeD (lexx (V A)) bound_eta) _.
by rewrite -(fineK finite_mass) -EFinD addrC subrK.
Qed.

End CompactnessLocalOpenBounds.
