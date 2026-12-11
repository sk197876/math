(** Federer (1969), 4.2.26, p. 431. Split the set of positive
    mass density according to whether the representative density
    vanishes. All comparisons use outer measure on arbitrary sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureDensityUP
  MeasureDensityNullSets MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification NonnegativeDensitySetLowerBound
  RealFiniteDensityIntegral MeasureSplit
  SummableRealFunctionUP ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_hausdorff_integer_weight_lower]: a positive
    natural multiplicity weighs Hausdorff measure by at least one,
    as in Federer 4.2.26, p. 431, from 2.4.10, p. 85. *)
Local Lemma nu_hausdorff_integer_weight_lower (R : realType)
    (X : choiceType) (H G : set X -> \bar R) (hH : is_measure H)
    (k : X -> nat) (A : set X) :
  is_measure_density H (real_total_integrand (fun x => (k x)%:R)) G ->
  (forall x, A x -> (0 < k x)%N) -> (H A <= G A)%E.
Proof.
move=> hD hA.
have hPos x : (0 <= ((k x)%:R : R)%:E)%E by rewrite lee_fin ler0n.
have hLower x : A x -> (1 <= ((k x)%:R : R)%:E)%E.
  by move=> hx; rewrite lee_fin ler1n; exact: hA x hx.
have h := @nonnegative_density_set_lower_bound R X H G hH
  (fun x => ((k x)%:R)%:E) A 1 (real_finite_density_total_laws hD)
  hPos (ltr01) hLower.
by rewrite mul1e in h.
Qed.

(** Source for [nu_hausdorff_integer_weight_zero]: the zero
    density contributes zero variation on every subset, as used in
    Federer 4.2.26, p. 431, from 2.4.10, p. 85. *)
Local Lemma nu_hausdorff_integer_weight_zero (R : realType)
    (X : choiceType) (H G : set X -> \bar R) (hH : is_measure H)
    (hG : is_measure G) (k : X -> nat) (A : set X) :
  is_measure_density H (real_total_integrand (fun x => (k x)%:R)) G ->
  (forall x, A x -> k x = 0%N) -> G A = 0%E.
Proof.
move=> hD hA.
have h := @finite_real_density_zero_locus_null R X H G hH
  (fun x => (k x)%:R) hD.
apply: (measure_null_subset hG _ h) => x hx.
change (((k x)%:R : R) = 0); by rewrite (@hA x hx).
Qed.

(** Source for [nu_hausdorff_integer_density_comparison]:
    the partition argument of Federer 4.2.26, p. 431. The
    integer densities identify which part is charged by the
    representative and which by the removed multiple. *)
Lemma nu_hausdorff_integer_density_comparison (R : realType)
    (X : choiceType) (H G P Q : set X -> \bar R)
    (s t q : X -> nat) (c : R) (W E : set X) :
  is_measure H -> is_measure G -> is_measure P -> is_measure Q ->
  is_measure_density H (real_total_integrand (fun x => (s x)%:R)) G ->
  is_measure_density H (real_total_integrand (fun x => (t x)%:R)) P ->
  is_measure_density H (real_total_integrand (fun x => (q x)%:R)) Q ->
  0 < c -> (forall A, P A = 0%E -> G A = (c%:E * Q A)%E) ->
  measure_almost_everywhere H E ->
  (forall x, W x -> E x -> (0 < s x)%N) ->
  (H W <= (c^-1)%:E * G W + P W)%E.
Proof.
move=> hH hG hP hQ hDS hDT hDQ hc hScale hGood hW.
pose V := W `&` E.
pose A := [set x | V x /\ t x = 0%N /\ (0 < q x)%N].
pose B := [set x | V x /\ (0 < t x)%N].
pose Z := [set x | V x /\ t x = 0%N /\ q x = 0%N].
have hWV : H W = H V.
  apply: (@measure_null_modification_value R X H hH W V (~` E) hGood)
    => x hx.
  have he : E x by apply: contrapT => hn; exact: hx hn.
  by split=> [h|[h _]]; [split|].
have hCover : V `<=` (A `|` B) `|` Z.
  move=> x hx; case: (posnP (t x)) => hT.
  - case: (posnP (q x)) => hQ'.
    + by right; split; [exact hx|split].
    by left; left; split; [exact hx|split].
  by left; right; split.
have hZP : P Z = 0%E.
  exact: (@nu_hausdorff_integer_weight_zero R X H P hH hP t Z hDT
    (fun x h => h.2.1)).
have hZQ : Q Z = 0%E.
  exact: (@nu_hausdorff_integer_weight_zero R X H Q hH hQ q Z hDQ
    (fun x h => h.2.2)).
have hZG : G Z = 0%E by rewrite (@hScale Z hZP) hZQ mule0.
have hZ : H Z = 0%E.
  have hLower := @nu_hausdorff_integer_weight_lower R X H G hH s Z hDS
    (fun x h => hW x h.1.1 h.1.2).
  move: hLower; rewrite hZG => hLower.
  apply/eqP; by rewrite eq_le hLower (measure_nonnegative hH).
have hAP : P A = 0%E.
  exact: (@nu_hausdorff_integer_weight_zero R X H P hH hP t A hDT
    (fun x h => h.2.1)).
have hAQ : Q A = ((c^-1)%:E * G A)%E.
  rewrite (@hScale A hAP) muleA -EFinM mulVf ?mul1e //.
  exact: lt0r_neq0 hc.
have hAL := @nu_hausdorff_integer_weight_lower R X H Q hH q A hDQ
  (fun x h => h.2.2).
have hBL := @nu_hausdorff_integer_weight_lower R X H P hH t B hDT
  (fun x h => h.2).
have hAG : (G A <= G W)%E.
  exact: (@measure_mono R X G hG A W (fun x hx => hx.1.1)).
have hBP : (P B <= P W)%E.
  exact: (@measure_mono R X P hP B W (fun x hx => hx.1.1)).
have hCInv : (0 <= (c^-1)%:E)%E by rewrite lee_fin invr_ge0; exact: ltW hc.
have hW1 := @measure_binary_cover R X H hH V (A `|` B) Z hCover.
rewrite hZ adde0 in hW1.
have hW2 := @measure_binary_cover R X H hH (A `|` B) A B (fun x h => h).
rewrite hWV; apply: le_trans hW1 (le_trans hW2 _).
rewrite hAQ in hAL.
exact: leeD (le_trans hAL (lee_wpmul2l hCInv hAG)) (le_trans hBL hBP).
Qed.
