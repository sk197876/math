(** Federer (1969), 4.2.26, pp. 425, 429 and 431. Compact
    supports modulo nu and a Euclidean ball with an interior
    margin for the approximating currents. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry IntegralCurrentClassesUP
  FlatChainsModNuCongruence FlatChainsModNuInterior
  AdmissibleDeformationPushforward
  BoundaryRectifiabilityLocalReplacement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_support_compact]: the support
    modulo nu of Federer 4.2.26, p. 425 is a closed subset
    of the ordinary compact support of the given integral flat
    current. This supports the approximation on pp. 429 and 431. *)
Lemma nu_deformation_support_compact (R : realType)
    (h2 : (1 + 1 : R) != 0) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu m : nat) (T : @current_space R h2 n U hU m) :
  @is_integral_flat_current R h2 n U hU m T ->
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (@nu_support R h2 n U hU nu m T).
Proof.
move=> hT.
pose XT := real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose CT := @current_space R h2 n U hU m.
pose S := @nu_support R h2 n U hU nu m T.
pose spt := @current_support R h2 n U hU m.
pose D := [set Y : CT | @is_integral_flat_current R h2 n U hU m Y /\
  @nu_congruent R h2 n U hU nu m Y T].
have e : S = \bigcap_(Y in D) spt Y.
  apply/seteqP; split=> x hx.
  - by move=> Y [hY hC]; exact: hx Y hY hC.
  - by move=> Y hY hC; exact: hx Y (conj hY hC).
have hClosed : @closed XT S.
  rewrite e; apply: closed_bigI => Y [[K hK] _].
  exact: compact_closed (@metric_hausdorff R XT) (nu_flat_support_compact hK).
have hSub : S `<=` spt T := @federer_4_2_26_support_subset
  R h2 n U hU nu m T hT.
have [K hK] := hT.
have hC := @nu_flat_support_compact R h2 n U hU K m T hK.
have eI : spt T `&` S = S := setIidr hSub.
change (@compact XT S).
rewrite -eI.
exact: compact_closedI hC hClosed.
Qed.

(** Source for [nu_deformation_support_ball]: the compact
    support of an integral flat current lies in the interior
    of a positive-radius Euclidean ball, for the common index
    in Federer 4.2.26, pp. 429 and 431. *)
Lemma nu_deformation_support_ball (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (T : @current_space R h2 n (@setT (R_n R n))
      (fun x _ => @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) m) :
  let NX := inner_norm (@euclidean_inner_productP R n) in
  let hU := fun (x : R_n R n) (_ : True) =>
    @norm_full_domain_interior R (R_n R n) NX x in
  @is_integral_flat_current R h2 n setT hU m T ->
  exists c : R, 0 < c /\
    forall x, @current_support R h2 n setT hU m T x ->
      norm_domain_interior NX (smooth_compact_carrier
        (@closed_ball_index R n (0 : R_n R n) c)) x.
Proof.
move=> NX hU [K hK].
have hC := @nu_flat_support_compact R h2 n setT hU K m T hK.
have [a hA] := admissible_compact_norm_bound hC.
pose c := `|a| + 1.
have hc : 0 < c by rewrite /c; have := normr_ge0 a; lra.
have ha : a < c.
  apply: le_lt_trans (ler_norm a) _.
  by rewrite /c; lra.
exists c; split; first exact hc.
move=> x hx.
have hxc := le_lt_trans (hA x hx) ha.
exists (c - NX x); split; first by rewrite subr_gt0.
move=> h hh.
change (is_true (NX (x + h - 0) <= c)).
rewrite subr0.
have hN := real_seminorm_triangle
  (inner_norm_real_norm (@euclidean_inner_productP R n)).1 x h.
apply: le_trans hN _.
change (is_true (NX x + NX h <= c)).
apply: ltW.
change (is_true (NX h < c - NX x)) in hh.
by move: hh; rewrite ltrBrDl addrC.
Qed.
