(** Menne (2012), Lemma 5.7, p. 30, with the number γ(m) of Menne (2010),
    3.3, p. 380. The proof of 5.7 decreases δ_5 to at most
    (2γ(m)m)^{−m}/α(m), where γ(m) is the γ_m of Menne (2010), 3.3. The
    hypothesis [menne2012_isoperimetric_constants] of
    [menne2012_5_7_of] asks for some γ > 0 with the inequality of 3.3 in
    every positive codimension. The number [menne_3_3_gamma] m is such a γ
    by [menne_3_3_gamma_properties] (Menne (2009), 2.2 and 2.4). Hence
    5.7 follows from Menne (2010), 3.11, Menne (2009), 2.5, and Menne
    (2012), 3.14.

    Divergences: none. The witness of the existential hypothesis is the
    literal γ_m of 3.3. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Menne2010 Require Import DensityLowerBoundStatement Menne2009IsoperimetricStatement
  Menne2009Remark24 MultilayerStatements Menne2009Statements MultilayerVariableOffset RadialDensityPrerequisite.
From Menne2012 Require Import Lemma57Statement Lemma314Statement Lemma57Approximation
  Lemma57Proof Lemma314.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Lemma57Gamma.
Variable R : realType.

(** Source for [menne2012_isoperimetric_constants_gamma]: Menne (2010),
    3.3, p. 380, and Menne (2012), proof of 5.7, p. 30: for m, k ∈ P the
    number γ_m of 3.3 is positive and has the property of 3.3 in
    codimension k. Direct formalisation, from
    [menne_3_3_gamma_properties]. *)
Lemma menne2012_isoperimetric_constants_gamma (m k : nat) : (0 < m)%N ->
  0 < menne_3_3_gamma R m /\
  menne_3_3_isoperimetric_property m k (menne_3_3_gamma R m).
Proof. by move=> m_pos; have [? ? _ _] := menne_3_3_gamma_properties R m_pos. Qed.

(** Source for [menne2012_isoperimetric_constants_of_gamma]: Menne
    (2012), proof of 5.7, p. 30, "γ(m)" with Menne (2010), 3.3: the
    hypothesis [menne2012_isoperimetric_constants] holds with
    γ = γ_m. Direct formalisation. *)
Theorem menne2012_isoperimetric_constants_of_gamma :
  menne2012_isoperimetric_constants R.
Proof.
move=> m k m_pos _.
have [gamma_pos gamma_prop] := menne2012_isoperimetric_constants_gamma k m_pos.
by exists (menne_3_3_gamma R m).
Qed.

(** Source for [menne2012_5_7_of_gamma]: Menne (2012), Lemma 5.7(1)–(7),
    pp. 27–32. The statement [menne2012_5_7_statement] follows from
    Menne (2010), 3.11, Menne (2009), 2.5, and Menne (2012), 3.14, with
    γ(m) the γ_m of Menne (2010), 3.3. Direct formalisation, from
    [menne2012_5_7_of]. *)
Theorem menne2012_5_7_of_gamma :
  menne_3_11_statement R -> menne2009_2_5_statement R -> menne2012_3_14_statement R ->
  menne2012_5_7_statement R.
Proof.
move=> h311 h25 h314.
exact: menne2012_5_7_of h311 h25 h314 menne2012_isoperimetric_constants_of_gamma.
Qed.

(** Menne (2012), Lemma 5.7(1)–(7), pp. 27–32. *)
Theorem menne2012_5_7 : menne2012_5_7_statement R.
Proof.
apply: menne2012_5_7_of_gamma.
- exact: (@menne_3_11 R).
- exact: (@menne2009_2_5_radial R).
- exact: (@menne2012_3_14 R).
Qed.

End Lemma57Gamma.
