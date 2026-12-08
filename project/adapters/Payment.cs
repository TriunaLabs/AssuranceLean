using System;
using System.Globalization;
using System.Runtime.InteropServices;
using System.Text;

// The bridge passes a private SQLite candidate and the signed transfer arguments.
internal static class Payment {
    [DllImport("winsqlite3", CallingConvention = CallingConvention.Cdecl)]
    private static extern int sqlite3_open_v2(byte[] path, out IntPtr db, int flags, IntPtr vfs);
    [DllImport("winsqlite3", CallingConvention = CallingConvention.Cdecl)]
    private static extern int sqlite3_exec(IntPtr db, byte[] sql, IntPtr callback, IntPtr arg, IntPtr error);
    [DllImport("winsqlite3", CallingConvention = CallingConvention.Cdecl)]
    private static extern int sqlite3_close(IntPtr db);

    private static byte[] Utf8(string s) { return Encoding.UTF8.GetBytes(s + "\0"); }
    private static string Text(string s) {
        return "CAST(X'" + BitConverter.ToString(Encoding.UTF8.GetBytes(s)).Replace("-", "") + "' AS TEXT)";
    }
    private static void Exec(IntPtr db, string sql) {
        int result = sqlite3_exec(db, Utf8(sql), IntPtr.Zero, IntPtr.Zero, IntPtr.Zero);
        if (result != 0) throw new InvalidOperationException("SQLite status " + result);
    }
    public static int Main(string[] args) {
        if (args.Length != 8) return 2;
        int units = Int32.Parse(args[7], CultureInfo.InvariantCulture);
        if (units <= 0 || args[5] == args[6]) return 2;
        IntPtr db;
        if (sqlite3_open_v2(Utf8(args[0]), out db, 2, IntPtr.Zero) != 0) return 3;
        try {
            string identity = String.Join(",", Array.ConvertAll(new[]{args[1],args[2],args[3],args[4]}, Text));
            string details = Text(args[5]) + "," + Text(args[6]) + "," + units.ToString(CultureInfo.InvariantCulture) + ",''";
            Exec(db, "BEGIN IMMEDIATE");
            Exec(db, "INSERT INTO events VALUES (" + identity + ",'charge'," + details + ")");
            Exec(db, "INSERT INTO events VALUES (" + identity + ",'audit'," + details + ")");
            Exec(db, "COMMIT");
        } finally { sqlite3_close(db); }
        return 0;
    }
}
